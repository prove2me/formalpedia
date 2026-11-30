-- Prove2me | solution 1 for Hlawka330.b1r37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:34:08.065326+00:00
-- url     : https://prove2.me/submissions/afa6729b-71b7-47c4-99e5-0e2442a8ac2e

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

def gridExponentsRelative1079d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222855603092, 10222855603095), (10447161450611, 10447161450614), (10672904791638, 10672904791641),
  (10900073176625, 10900073176628), (11128654445932, 11128654445935), (11358636718954, 11358636718957), (11590008383818, 11590008383821),
  (11822758087585, 11822758087588), (12056874726956, 12056874726959), (12292347439424, 12292347439427), (12529165594858, 12529165594861),
  (12767318787493, 12767318787496), (13006796828297, 13006796828300), (13247589737688, 13247589737691), (13489687738596, 13489687738599),
  (13733081249832, 13733081249835), (13977760879758, 13977760879761), (14223717420237, 14223717420240), (14470941840847, 14470941840850),
  (14719425283346, 14719425283349), (14969159056373, 14969159056376), (15220134630375, 15220134630378), (15472343632737, 15472343632740),
  (15725777843127, 15725777843130), (15980429189017, 15980429189020), (16236289741394, 16236289741397), (16493351710636, 16493351710639),
  (16751607442556, 16751607442559), (17011049414594, 17011049414597), (17271670232160, 17271670232163), (17533462625117, 17533462625120),
  (17796419444395, 17796419444398), (18060533658731, 18060533658734), (18325798351529, 18325798351532), (18592206717842, 18592206717845),
  (18859752061451, 18859752061454), (19128427792061, 19128427792064), (19398227422586, 19398227422589), (19669144566538, 19669144566541),
  (19941172935504, 19941172935507), (20214306336705, 20214306336708), (20488538670647, 20488538670650), (20763863928847, 20763863928850),
  (21040276191631, 21040276191634), (21317769626016, 21317769626019), (21596338483650, 21596338483653), (21875977098826, 21875977098829),
  (22156679886560, 22156679886563), (22438441340726, 22438441340729), (22721256032257, 22721256032260), (23005118607395, 23005118607398),
  (23290023786002, 23290023786005), (23575966359919, 23575966359922), (23862941191378, 23862941191381), (24150943211460, 24150943211463),
  (24439967418600, 24439967418603), (24730008877141, 24730008877144), (25021062715921, 25021062715924), (25313124126912, 25313124126915),
  (25606188363893, 25606188363896), (25900250741163, 25900250741166), (26195306632289, 26195306632292), (26491351468892, 26491351468895),
  (26788380739467, 26788380739470)
]

def supportGridRelative1079d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1079d320n64[i.val]!⟩

theorem supportGridValidRelative1079d320n64 : supportGridRelative1079d320n64.Valid (1079/759:ℚ) (1079/759:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (539/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2284558518171/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1571239419113/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12284558518171/10000000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12284558518171/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(539/160:ℚ)) ⟨12284558518171, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3463949484321/2500000000000 : ℝ) ^ (539/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3463949484321/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(539/160:ℚ)) ⟨3463949484321, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (539/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(276283817/225706250:ℚ),(9811332849/4514125000:ℚ),(720403/1000000:ℚ),(2284558518171/10000000000000:ℚ),(1571239419113/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0370_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(215377/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_0_valid : cap_relativeHlawka330Band1Box0370_0.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_0) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2607/6250000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_1_valid : cap_relativeHlawka330Band1Box0370_1.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_1) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997829195021/10000000000000:ℚ),(389041/100000000:ℚ),(215363/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_2_valid : cap_relativeHlawka330Band1Box0370_2.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_2) (p:=(539/160:ℚ)) (caps:=![⟨(878255359/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977656584969/10000000000000:ℚ),(40057/2000000:ℚ),(215239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_3_valid : cap_relativeHlawka330Band1Box0370_3.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_3) (p:=(539/160:ℚ)) (caps:=![⟨(907226247/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(907226247/1000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(215377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_4_valid : cap_relativeHlawka330Band1Box0370_4.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_4) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995531316603/2000000000000:ℚ),(110841/10000000:ℚ),(40057/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_5_valid : cap_relativeHlawka330Band1Box0370_5.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_5) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(907226247/1000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0370_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001603/2000000000000:ℚ),(1109113/100000000:ℚ),(1109113/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0370_6_valid : cap_relativeHlawka330Band1Box0370_6.Valid (539/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0370_6) (p:=(539/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(93715279379/10000000000000:ℚ),(93715279379/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0370 : ChartReplay 64 117 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1079d320n64 (by decide) (1079/759:ℚ) 25177674421908783212857068867915800845285362645031500450108697217361743827387512604094298204084480195247728949826627870652402860380132880578418019967706386891625373027209780691057834103567272374520330165771194365661329974073656944457676268553051321622534027045490674604549069149798258105432018549792683005394819620955841421717672923030694994232274779839299275033618706497163890081921434956199098864144842005667758622543316720280300635520733317862844560709861208411132112088921342957414463463475364291278057196883900558400911912062937809565362861101488997111215151465670171020217581233290926614959267616219688003024680088025369146301178749966244847708906587737194346797976912739450338599402917844405088067173754239093399308750813121742692663935239326210328310629370891476571922087788064405171055776107260042456379247900868095330234355108542961306289827212011528672847863902989534744577634797580582937503296933403599512044264279422810460117737027273989190711544000002182838776012172088794315687943920080686023852486924880268084786999486422088301188978896603743701169879810921948396410715347688767286456588982859507285417672552493953583695857986985383931346283642861021326703026394568790292437780753865808388977147496506839020278943331742239605765529285106357353447816858963592435603058718148097539065835280002609920195263809938895185625621302663924620100501747706848219376156915386819658030521709633810096238644100313790217681934054033750605132498912396806232602442096104834487142922923512512903802322159323998019227576920234810265122666292110809562727647416833165297243784237900999048745106802537364436718028800015460683294058531415778352479162057884655236750254045802882519895020802153912107595069939394104091538969719579451035166259155283215358545468477303978416930579795711298246777711534943312208879219733187075373716917856895779626743156111146898176678482306694003344115214949081145635166622294840275218374517108948785717094324898712169548847137371921614965727910682702238723274250840246876751192868657215911218749685112929747233525696218713031905624238001595646031663664991036126917281455515430737826900268300037531349726946916442848235216004315114069978752584592947639644749331993551303577950651185339576974478071399650003963433905533327094717261845394999653384332372116408034640508839085053214698800747778087336670066352531002310622139710232473201656312732856689045233415532524289918833259411889018587973555500834455208755317037076194758164386592494561922883116312774587912986712265226084659146854256605533253571218178037328360168426197142625074036629414840589267114840880102960947020971016759468747925367642266124106089442787962861412540515444355545389265863057439005881868629950669012402942412783045954023972494898826076872506975650546451988352784553038637411662104950114484220734659549490127537867463984283647751371175768824639908006102757030630974830686803817179898813547978875815597807818838289695932025010487855478805800772903459873552610744652966792688156633478632745311412052124745431653864477283453929407493023983 j.val
  caps := ![cap_relativeHlawka330Band1Box0370_0,cap_relativeHlawka330Band1Box0370_1,cap_relativeHlawka330Band1Box0370_2,cap_relativeHlawka330Band1Box0370_3,cap_relativeHlawka330Band1Box0370_4,cap_relativeHlawka330Band1Box0370_5,cap_relativeHlawka330Band1Box0370_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0370_0 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771120385959385698720965010127475818371414042501166272039279574543466589704991361201552809952805693956901412813639861162606275412855168632587615602648520133193063581604330870032619805683561832951213212870830026819117967192429352528201959292293376 (-39213777388011830075506959/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_1 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771322822710058514986908333919482140601504965192635304665085302631804464843061622170077147258676463763500902741962193088260640589932851537623962419886750978474029449804065512665347562495995303675729228527674203623478146954401001444663528601964800 (-39215882446947276513029049/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_2 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771414429767716628672824927006596527785622045169533146639359786085045021143609588796026113528382978896652368182909676964217142946147313121808328661364279256045920260311651046608374341894887852982914511153680650993955784377364120730938510784090241 (-39216834944734895265404049/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_3 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3772042030579279798300282135022491845519797764891222260690547250928407340015464732984459462821066566533305518424106624040407409002724895609006781411595570874397486121710087624924735806842785094556290572840084728718587953594321310364727814939758850 (-78446720659875322369953417/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_4 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771797970832264080331449111918757338329626294813090637484031762794636865795116435151320852150130426280387187425765494065886694133652848907116605262380686179944558970513470910070048231364112973004797789898325297432830244177020145104645437604253952 (-78441646403124786469413189/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_5 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771773252294385766937919561813459860991487565065847204420027324421965803197684927928485304695323014601012340751437252024219973069106991219499712625391364542716471846172403743813462970738643334425522082716658853840315501545303580605850459574915328 (-78441133367637583118763189/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_6 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771622206139322786350286475486939313998134034007378358563565222366828125628947108415479035461646277544208688684648611314447630742969078331053052470030564371093248758757725180688558563630652016299650615103047721370599134339400025550257260566434048 (-7843799043152365717015623/1805650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_7 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3770707411862380359849433679716328520000250825976149722130013207843422897667865544567397559545914444167467488093704344639880803879641660331802452410687924196644921659911143751223746092084767619864787645498919165551343034021071268166431189296390272 (-78418965265951131494013189/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_8 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3770238905707676239358014210054290845720098508087027637205832605241192393386629449186947293611599627844235541908454016327816185680257228801181151769592130577418232097620119635559165202345479341114696577239646467919746273834631626810788865473937536 (-78409223840028026117055501/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_9 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771736265651828349546722260677416074723270261005948025424943998138041048308987923716768427388724628348847524734413005747674644070298075891928650701583809253289831378201138410892571194763557351193241736364080814991947283765881081445719651021250688 (-39220182060189098243699271/9028250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_10 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771569617384869716948515215931045450074298317797646690726887524283517567881216335288198704124093314975001093733233333980543814874062478350028542171950024243104273983541639184198573005934396851524393422078695865998709314194521079715521278528094338 (-78436899003247979867784729/18056500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_11 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771198813269765982563212027250363791365913845391589176394645283323766519493977610985776805447482327238903720714184001058237280330587604948857811334987711321172488027788155781205844919782013712442379798083032637605982043510659165260382212403212418 (-15685837251842121364985277/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_12 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3770530735526840625835913824339540355945508621151003121190007017745993938861361833985819895008540518035739276252364004046636341547524180426474660719658244692908071152590143639280019251830832222943420136784510185490897600647776557713213570998096134 (-15683058288026667981750831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_13 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3771388773540309136201475135926344500762485993749886721639129037628445318758287214444977366501312763305180434291207153300106800280395736012208551925637779297165624969875195579427085225522123315283493369331564679296786778990714909442976081915695364 (-15686627404522109839110831/3611300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0370_14 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3768179322749720778773505653508718932751838681706360822285420830422635607594082011553196149221512525778308982618850230057633297699386608568688365825651431872694722627503519806937643277859241542320950694508732197712351602248080680126094457019273346 (-7836638994509552122872777/1805650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0370 : ChartTree 117 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0370_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0370_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0370_2)
                    (.leaf leaf_relativeHlawka330Band1Box0370_3))))
              (.leaf leaf_relativeHlawka330Band1Box0370_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0370_5)
              (.leaf leaf_relativeHlawka330Band1Box0370_6)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0370_7)
              (.leaf leaf_relativeHlawka330Band1Box0370_8))
            (.leaf leaf_relativeHlawka330Band1Box0370_9)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0370_10)
          (.leaf leaf_relativeHlawka330Band1Box0370_11)))
      (.leaf leaf_relativeHlawka330Band1Box0370_12))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0370_13)
      (.leaf leaf_relativeHlawka330Band1Box0370_14))

private def supportIndex_relativeHlawka330Band1Box0370 {n : ℕ} (start : ℕ) (h : start+n≤117)
    (j : Fin n) : Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0370_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0370.support (supportIndex_relativeHlawka330Band1Box0370 0 (by decide) j)).witness).Valid supportGridRelative1079d320n64 (1079/759:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0370_through117 : ∀ j : Fin 53, ((model_relativeHlawka330Band1Box0370.support (supportIndex_relativeHlawka330Band1Box0370 64 (by decide) j)).witness).Valid supportGridRelative1079d320n64 (1079/759:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0370 : ∀ j, ((model_relativeHlawka330Band1Box0370.support j).witness).Valid supportGridRelative1079d320n64 (1079/759:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0370 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0370_through64 a
    rwa [hEq] at hValid
  by_cases ht117 : j.val<117
  · let a : Fin 53 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0370 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0370_through117 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0370_0_valid : leaf_relativeHlawka330Band1Box0370_0.Valid model_relativeHlawka330Band1Box0370 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0370_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_1_valid : leaf_relativeHlawka330Band1Box0370_1.Valid model_relativeHlawka330Band1Box0370 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0370_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_2_valid : leaf_relativeHlawka330Band1Box0370_2.Valid model_relativeHlawka330Band1Box0370 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0370_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_3_valid : leaf_relativeHlawka330Band1Box0370_3.Valid model_relativeHlawka330Band1Box0370 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0370_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_4_valid : leaf_relativeHlawka330Band1Box0370_4.Valid model_relativeHlawka330Band1Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0370_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_5_valid : leaf_relativeHlawka330Band1Box0370_5.Valid model_relativeHlawka330Band1Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0370_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_6_valid : leaf_relativeHlawka330Band1Box0370_6.Valid model_relativeHlawka330Band1Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0370_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_7_valid : leaf_relativeHlawka330Band1Box0370_7.Valid model_relativeHlawka330Band1Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0370_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_8_valid : leaf_relativeHlawka330Band1Box0370_8.Valid model_relativeHlawka330Band1Box0370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0370_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_9_valid : leaf_relativeHlawka330Band1Box0370_9.Valid model_relativeHlawka330Band1Box0370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0370_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_10_valid : leaf_relativeHlawka330Band1Box0370_10.Valid model_relativeHlawka330Band1Box0370 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0370_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_11_valid : leaf_relativeHlawka330Band1Box0370_11.Valid model_relativeHlawka330Band1Box0370 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0370_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_12_valid : leaf_relativeHlawka330Band1Box0370_12.Valid model_relativeHlawka330Band1Box0370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0370_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_13_valid : leaf_relativeHlawka330Band1Box0370_13.Valid model_relativeHlawka330Band1Box0370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0370_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0370_14_valid : leaf_relativeHlawka330Band1Box0370_14.Valid model_relativeHlawka330Band1Box0370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0370_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0370 : tree_relativeHlawka330Band1Box0370.Valid model_relativeHlawka330Band1Box0370 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0370_0_valid,⟨leaf_relativeHlawka330Band1Box0370_1_valid,⟨leaf_relativeHlawka330Band1Box0370_2_valid,leaf_relativeHlawka330Band1Box0370_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0370_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0370_5_valid,leaf_relativeHlawka330Band1Box0370_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0370_7_valid,leaf_relativeHlawka330Band1Box0370_8_valid⟩,leaf_relativeHlawka330Band1Box0370_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0370_10_valid,leaf_relativeHlawka330Band1Box0370_11_valid⟩⟩,leaf_relativeHlawka330Band1Box0370_12_valid⟩,⟨leaf_relativeHlawka330Band1Box0370_13_valid,leaf_relativeHlawka330Band1Box0370_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0370 (p : ℝ) (hpa : (539/160 : ℝ)≤p) (hpb : p≤(1079/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0370.orders model_relativeHlawka330Band1Box0370.signs := by
    simpa only [model_relativeHlawka330Band1Box0370,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0370.orders model_relativeHlawka330Band1Box0370.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0370.orders model_relativeHlawka330Band1Box0370.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0370.caps j).Valid (539/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0370_0_valid
    · exact cap_relativeHlawka330Band1Box0370_1_valid
    · exact cap_relativeHlawka330Band1Box0370_2_valid
    · exact cap_relativeHlawka330Band1Box0370_3_valid
    · exact cap_relativeHlawka330Band1Box0370_4_valid
    · exact cap_relativeHlawka330Band1Box0370_5_valid
    · exact cap_relativeHlawka330Band1Box0370_6_valid
  have hExtra : model_relativeHlawka330Band1Box0370.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0370.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0370,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0370.signs i (model_relativeHlawka330Band1Box0370.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0370 p (539/160 : ℝ) (1079/320:ℚ) (1079/759:ℚ) supportGridRelative1079d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1079d320n64,support_relativeHlawka330Band1Box0370,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0370 valid_relativeHlawka330Band1Box0370
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (539/160 : ℝ)≤p) (hb : p≤(1079/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (276283817/225706250 : ℝ) (9811332849/4514125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0370 p ha hb X h he ht

#print axioms solution
