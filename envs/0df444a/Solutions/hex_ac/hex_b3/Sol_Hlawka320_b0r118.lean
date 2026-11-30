-- Prove2me | solution 1 for Hlawka320.b0r118
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:19:15.555495+00:00
-- url     : https://prove2.me/submissions/c38154f2-ae97-4004-9d93-314f2c70d464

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

def gridExponentsRelative259d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226869535864, 10226869535867), (10455304405843, 10455304405846), (10685291447079, 10685291447082),
  (10916817802889, 10916817802892), (11149870911233, 11149870911236), (11384438493768, 11384438493771), (11620508545471, 11620508545474),
  (11858069324778, 11858069324781), (12097109344208, 12097109344211), (12337617361452, 12337617361455), (12579582370886, 12579582370889),
  (12822993595489, 12822993595492), (13067840479139, 13067840479142), (13314112679269, 13314112679272), (13561800059854, 13561800059857),
  (13810892684715, 13810892684718), (14061380811126, 14061380811129), (14313254883698, 14313254883701), (14566505528527, 14566505528530),
  (14821123547600, 14821123547603), (15077099913431, 15077099913434), (15334425763925, 15334425763928), (15593092397458, 15593092397461),
  (15853091268152, 15853091268155), (16114413981345, 16114413981348), (16377052289244, 16377052289247), (16640998086745, 16640998086748),
  (16906243407423, 16906243407426), (17172780419669, 17172780419672), (17440601422985, 17440601422988), (17709698844411, 17709698844414),
  (17980065235089, 17980065235092), (18251693266958, 18251693266961), (18524575729561, 18524575729564), (18798705526981, 18798705526984),
  (19074075674873, 19074075674876), (19350679297617, 19350679297620), (19628509625556, 19628509625559), (19907559992341, 19907559992344),
  (20187823832365, 20187823832368), (20469294678284, 20469294678287), (20751966158620, 20751966158623), (21035831995452, 21035831995455),
  (21320886002175, 21320886002178), (21607122081336, 21607122081339), (21894534222547, 21894534222550), (22183116500451, 22183116500454),
  (22472863072772, 22472863072775), (22763768178409, 22763768178412), (23055826135605, 23055826135608), (23349031340161, 23349031340164),
  (23643378263714, 23643378263717), (23938861452063, 23938861452066), (24235475523547, 24235475523550), (24533215167476, 24533215167479),
  (24832075142602, 24832075142605), (25132050275639, 25132050275642), (25433135459827, 25433135459830), (25735325653538, 25735325653541),
  (26038615878921, 26038615878924), (26343001220584, 26343001220587), (26648476824321, 26648476824324), (26955037895865, 26955037895868),
  (27262679699683, 27262679699686)
]

def supportGridRelative259d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative259d80n64[i.val]!⟩

theorem supportGridValidRelative259d80n64 : supportGridRelative259d80n64.Valid (259/179:ℚ) (259/179:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box1180_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1180_0_valid : cap_relativeHlawka320Band0Box1180_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1180_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1180_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1180_1_valid : cap_relativeHlawka320Band0Box1180_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1180_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1180_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1180_2_valid : cap_relativeHlawka320Band0Box1180_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1180_2) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1180_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1180_3_valid : cap_relativeHlawka320Band0Box1180_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1180_3) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1180_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486139936457/2500000000000:ℚ),(252081/10000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1180_4_valid : cap_relativeHlawka320Band0Box1180_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1180_4) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box1180 : ChartReplay 64 69 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 5425120382111978444926809614213767704099382440066082024036776227492250556765372267089177080117362885123526817995980702955868637190748874634003154805233358385313696770421884898653100261908701200654668549429372320613128270166977913129321878013321200329358958558087398520224361603815474682187313898804369176991453991712630497658082977320008576286761698470646980081210540363021190240589778813895294855557496322667739490366134061360400600146654590540044269976659261741260700851758408130277432965416172862179841159583262042699713198096042377572158116123277221692481454205809190020998447218172559714751946063321183610738074169415086343443812325501746149764054848014076707162098621217181841263789094307451567769310236225836443742420090300459665366273960854419598562179089362673023949309414745322116920794738305132342780595826845795275908587850064677645386208737081041313728932055763425301423450505669128549648130737478843212095465491467328687727432534922314986602769183270138226299597941863521591143187052231974012507754260180051664752956064010686198257006921405721786173397638616041827066485313708517605748969676997906386925654871081023436931097543508832214941997837525370399848386782079326905397963331385047524331692673080830902237924153806378630163847094554701282727496713111126923952721129297394883990420528575749408974729055413146770855806729691993133428707762947279617454370866175203498523581799824816551634010642685497582115312516227645626401376864562849457386335276017069204026661628148596005214727964548969923413354887617902116678042742378377933622519171103973387475322690372488372434632198487488662449428814213660286626906582108489654897234597936182019586471048177398804056510110959810775924781750839104908322930368825671713198438382396056537364367656705939565822152813730398966246708 j.val
  caps := ![cap_relativeHlawka320Band0Box1180_0,cap_relativeHlawka320Band0Box1180_1,cap_relativeHlawka320Band0Box1180_2,cap_relativeHlawka320Band0Box1180_3,cap_relativeHlawka320Band0Box1180_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box1180_0 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3488549000647706554765123675624618222021139721914855418618476213114623720572934945128905451249056104668867659837980156032301726893280857555640588969539275436238221351215652769012995598713502986731981250791807965002546535704874688785041199327400192 (-86386918265555987592003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_1 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3497740207370146510986042113019040151121014868444380517679081096576193836467541902356768587873502107434142525351937893465884608123073898009476949737900298346293787549702492730796106419718381553917001913509324391223024363955426215664588717263716481 (-43307261843371295657997/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_2 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3498856318379712665954647640317724310980637262246050854612432790952964477867906986221162461694237882132809265536305316274146331356039148673537946006006089231920627234770007658760192483170735990679233124900586915565896893688702328939311069180252418 (-86642157904071545881029/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_3 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3499244964642810643268505764720731195733431901168710521733126839709301910622056745652921166238831292680502052812409252379362846453008030136415620052042744732400993814033639035085384458678465662610033535866579364331836001625807510322374874420793600 (-21662946363597556490871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_4 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3499002050960774966825240083190990871818222994015782114860075701474228151226432533834192313353038936761296372273230847575439751170896098875536068204863712707646776687408970138310587461694609703862230101601666794441244434247584106563075305993720065 (-86645767534710085945683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_5 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3497230781486247412610082668045767120392443216411075226299350616483228742553439285048706444577890746331248126258047471478838116337977678478279272641904896552021789491104678770816143684210905919856015326026984363741301622626837803749253240203825409 (-21650476582642624584129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_6 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3499001582116010187639388231925816356899110739217326083095799181659734081311133889605388423840626408612506482170115983615871554731868108411250661848262910060763022629439609652964937563218815998867765675832372948932464677680070642337087492730441985 (-21661439118892458084129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_7 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3498824462982636624003475529711398386130551048218887245633349838476391520129273353238044070560900213648548719555967822876338338150257192501493368409353370399262585756500391565531875931413827763635199002638224554178264676205055124320716148501172482 (-21660342219222975080211/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_8 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3497469892316301323885726707075288843691105442783580699548737251171133371440857567263747878105986336337209649239117227486605106354173635930898192208265146839329497139127211730572668840996171653438638760960851197701227442114717264449802611671224578 (-21651956847372237984129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1180_9 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3499163073090556611672353891086068056412029994532562210104657428400776479813623029757088625008501069039470209905145565163298056711882202139905077424131732893428969564798149429440380529298678386859153853783043685276826819251954798705740551067848962 (-21662438857643258184129/5375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box1180 : ChartTree 69 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band0Box1180_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0Box1180_1)
        (.leaf leaf_relativeHlawka320Band0Box1180_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band0Box1180_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0Box1180_4)
            (.leaf leaf_relativeHlawka320Band0Box1180_5))
          (.leaf leaf_relativeHlawka320Band0Box1180_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box1180_7)
            (.leaf leaf_relativeHlawka320Band0Box1180_8))
          (.leaf leaf_relativeHlawka320Band0Box1180_9))))

private def supportIndex_relativeHlawka320Band0Box1180 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box1180_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box1180.support (supportIndex_relativeHlawka320Band0Box1180 0 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box1180_through69 : ∀ j : Fin 5, ((model_relativeHlawka320Band0Box1180.support (supportIndex_relativeHlawka320Band0Box1180 64 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box1180 : ∀ j, ((model_relativeHlawka320Band0Box1180.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box1180 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box1180_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box1180 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box1180_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box1180_0_valid : leaf_relativeHlawka320Band0Box1180_0.Valid model_relativeHlawka320Band0Box1180 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0Box1180_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_1_valid : leaf_relativeHlawka320Band0Box1180_1.Valid model_relativeHlawka320Band0Box1180 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box1180_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_2_valid : leaf_relativeHlawka320Band0Box1180_2.Valid model_relativeHlawka320Band0Box1180 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1180_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_3_valid : leaf_relativeHlawka320Band0Box1180_3.Valid model_relativeHlawka320Band0Box1180 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0Box1180_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_4_valid : leaf_relativeHlawka320Band0Box1180_4.Valid model_relativeHlawka320Band0Box1180 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0Box1180_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_5_valid : leaf_relativeHlawka320Band0Box1180_5.Valid model_relativeHlawka320Band0Box1180 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0Box1180_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_6_valid : leaf_relativeHlawka320Band0Box1180_6.Valid model_relativeHlawka320Band0Box1180 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0Box1180_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_7_valid : leaf_relativeHlawka320Band0Box1180_7.Valid model_relativeHlawka320Band0Box1180 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box1180_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_8_valid : leaf_relativeHlawka320Band0Box1180_8.Valid model_relativeHlawka320Band0Box1180 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box1180_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1180_9_valid : leaf_relativeHlawka320Band0Box1180_9.Valid model_relativeHlawka320Band0Box1180 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0Box1180_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box1180 : tree_relativeHlawka320Band0Box1180.Valid model_relativeHlawka320Band0Box1180 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band0Box1180_0_valid,⟨leaf_relativeHlawka320Band0Box1180_1_valid,leaf_relativeHlawka320Band0Box1180_2_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box1180_3_valid,⟨⟨⟨leaf_relativeHlawka320Band0Box1180_4_valid,leaf_relativeHlawka320Band0Box1180_5_valid⟩,leaf_relativeHlawka320Band0Box1180_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box1180_7_valid,leaf_relativeHlawka320Band0Box1180_8_valid⟩,leaf_relativeHlawka320Band0Box1180_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box1180 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box1180.orders model_relativeHlawka320Band0Box1180.signs := by
    simpa only [model_relativeHlawka320Band0Box1180,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box1180.orders model_relativeHlawka320Band0Box1180.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box1180.orders model_relativeHlawka320Band0Box1180.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box1180.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box1180_0_valid
    · exact cap_relativeHlawka320Band0Box1180_1_valid
    · exact cap_relativeHlawka320Band0Box1180_2_valid
    · exact cap_relativeHlawka320Band0Box1180_3_valid
    · exact cap_relativeHlawka320Band0Box1180_4_valid
  have hExtra : model_relativeHlawka320Band0Box1180.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box1180.extra.bound := by
    simp only [model_relativeHlawka320Band0Box1180,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box1180.signs i (model_relativeHlawka320Band0Box1180.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box1180 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0Box1180,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box1180 valid_relativeHlawka320Band0Box1180
private def cap_relativeHlawka320Band0Box1181_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1181_0_valid : cap_relativeHlawka320Band0Box1181_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1181_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1181_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1181_1_valid : cap_relativeHlawka320Band0Box1181_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1181_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1181_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1181_2_valid : cap_relativeHlawka320Band0Box1181_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1181_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1181_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1181_4_valid : cap_relativeHlawka320Band0Box1181_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1181_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box1181 : ChartReplay 64 60 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 114325303107617041770231467691477972554549166285639741606614756998968633692698980884778085399503561972166867287925063694055933596533762977421624871786663212725264641535697454737281897128599717171211155653758340082396706981865790693884757223395614361638750875290932031116874116542092222432404493715761578908667110628296654985756432337317793113334630344298763576294570786570865199779706881488293993897924274199871052749830663661079103364377543140974112720608199149327470412651220572065303588042023280156286981772123288855616855658986083874386900235837056725959912400043980384120137996279101713710661551096399697983949441261147877003164654218405985030049855840122040565821185581389904382930205385247183593664692513982855314668410153486660972566464766405200488779768559944987314812982366660700167968077921329620478157911782643645094353832726354880648799157894114756051643487335179865894966527113497754333424081026975399356744835124344995781072903212033210787354438345794435349815419816705828195568481265177534059235613510771524588655922662219818896876148947611345871610564805175600573301044536964050205966194887405277525214636863359629427242613944456720850251530995492246517341672231626004796999669210311147804249210863041904660527476065368249125003276591093309978804075499340686982361652640794603183756532591572066707298824519679369257034166098624985352412435898671994012622135421581918082305395133653118372978375038927139559187192745381481752928143795827616223379311481028633062085895889277131444400933866746228414403501816593714246185317043669313870394343 j.val
  caps := ![cap_relativeHlawka320Band0Box1181_0,cap_relativeHlawka320Band0Box1181_1,cap_relativeHlawka320Band0Box1181_2,cap_relativeHlawka320Band0Box1180_1,cap_relativeHlawka320Band0Box1181_4,cap_relativeHlawka320Band0Box1180_2,cap_relativeHlawka320Band0Box1180_3,cap_relativeHlawka320Band0Box1180_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box1181_0 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3497472236540125285004793868258726450312902948296532086554649751737674104614371038865174759092872627874323481112267795113468112651023601608901745917361937555656681914087256259816928348067128038981516002991512135942051217278494751484792268232380672 (-10825985744523549/2687500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_1 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3497471767695360264466335839713946402972773891533086417712616873750201442806174729161874658056252208841827631326190180716281549449539064105180647243440536001085032929295883147259412054731842867375189913221364223346668045058692357320504114503012608 (-1082598417465865286921/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_2 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3496270509267118811487410229703498673154541563821605223668298928889389184827765952973446828459226363235198527894336238958234129225200990090617011311764208263504206445484921416595191358245011513246061933431785600641877494546412039918717550579732736 (-86578128146208861538323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_3 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3486898823357157201719704776120127410509940653992126238286902341393768995214272120827032023254220219099941539507500753232380861605475299841350514867571086251385319711321569640562459341020907416727565717414935796012831351294468859189764703855452290 (-86346057988265963021481/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_4 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3498651276935902023034947603019977605873986572942109768956984172828300526047349927025209046318783204366969815846787270489549065805290763452216777808141889702288397290575840469287576268508477274029311445339349640960208963723151048938369933611684099 (-21659270630693205590871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_5 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3486567324061503834828338496477095413889107519668086616115879671867610380531653564059568740397066880170175807132789353136874860071042736979675174216979960091040501910278796630845846349182648221380371375274430352690723776308339353376323543553101952 (-86337847026093381007997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_6 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3499281300112083492838126705664562357688095230040951903890885468094285008340168971428819233034113884004385594251959220829306094477391379635273149509602908227962221672794991547884923869440692779551743446018384618328449617740573580834637672076333312 (-43326341234158107657997/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_7 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3498154327532132470795922296879136011774484330683772537494250441160732784163352400573448066504959006435906514835376835975274571335158150661612863941384349693897650868497380461333014050138089168992269841943024464533463798070859079016050379191537920 (-86624776856695271594513/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_8 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3496111753220366667303623277215501052052828976444566229895947834522915786780274949723130360617966586313908489408198957393243010018248316958069294026089933202706206491271227120798866618828078372892778834760862882624055408484052328680709736820429056 (-541088717338250625023/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_9 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3494668154142579647551857006669808264481566153926230899426003036060332691384405894202229299477535762437092146281193772927547947887411364398643558466854205218691651646551666689425095148169936221276677387185279839675009043489381582568694295753281666 (-27043264749261933/6718750000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_10 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3497610728074264423732072851767817841617904743170181351757945725918509039666000204407414648542272907987324329950140614879893682505659263219923928094448871853706584923276545036998640402644205041291856648496578991595035733722238664476678661199941891 (-86611314516944342748193/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_11 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3498335067188967858388515455919990490522210183636682405093770358243732275806617732009048191658629929612739393197190371817115082604126709194796060264618035416432614311624536144152282906256111961838094633494477895009107938396810756083669953645170947 (-86629251163904404792003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1181_12 : ReplayLeaf 60 8 := (decodeReplayLeaf 16 3494396927446135712358389665775501535916105108410596489981221359372878812403955714058242638937729554496300193222249915449223414271926458073685880433726767274313261930425952057805393604907516591026726252963774385599938831686066755883631255107694720 (-21632932958848588778371/5375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box1181 : ChartTree 60 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box1181_0)
            (.leaf leaf_relativeHlawka320Band0Box1181_1))
          (.leaf leaf_relativeHlawka320Band0Box1181_2))
        (.leaf leaf_relativeHlawka320Band0Box1181_3))
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0Box1181_4)
        (.leaf leaf_relativeHlawka320Band0Box1181_5)))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0Box1181_6)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0Box1181_7)
            (.leaf leaf_relativeHlawka320Band0Box1181_8)))
        (.leaf leaf_relativeHlawka320Band0Box1181_9))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0Box1181_10)
          (.leaf leaf_relativeHlawka320Band0Box1181_11))
        (.leaf leaf_relativeHlawka320Band0Box1181_12)))

private theorem support_relativeHlawka320Band0Box1181 : ∀ j, ((model_relativeHlawka320Band0Box1181.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0Box1181_0_valid : leaf_relativeHlawka320Band0Box1181_0.Valid model_relativeHlawka320Band0Box1181 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box1181_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_1_valid : leaf_relativeHlawka320Band0Box1181_1.Valid model_relativeHlawka320Band0Box1181 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box1181_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_2_valid : leaf_relativeHlawka320Band0Box1181_2.Valid model_relativeHlawka320Band0Box1181 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0Box1181_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_3_valid : leaf_relativeHlawka320Band0Box1181_3.Valid model_relativeHlawka320Band0Box1181 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box1181_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_4_valid : leaf_relativeHlawka320Band0Box1181_4.Valid model_relativeHlawka320Band0Box1181 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box1181_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_5_valid : leaf_relativeHlawka320Band0Box1181_5.Valid model_relativeHlawka320Band0Box1181 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1181_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_6_valid : leaf_relativeHlawka320Band0Box1181_6.Valid model_relativeHlawka320Band0Box1181 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box1181_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_7_valid : leaf_relativeHlawka320Band0Box1181_7.Valid model_relativeHlawka320Band0Box1181 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0Box1181_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_8_valid : leaf_relativeHlawka320Band0Box1181_8.Valid model_relativeHlawka320Band0Box1181 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0Box1181_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_9_valid : leaf_relativeHlawka320Band0Box1181_9.Valid model_relativeHlawka320Band0Box1181 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box1181_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_10_valid : leaf_relativeHlawka320Band0Box1181_10.Valid model_relativeHlawka320Band0Box1181 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0Box1181_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_11_valid : leaf_relativeHlawka320Band0Box1181_11.Valid model_relativeHlawka320Band0Box1181 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0Box1181_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1181_12_valid : leaf_relativeHlawka320Band0Box1181_12.Valid model_relativeHlawka320Band0Box1181 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1181_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box1181 : tree_relativeHlawka320Band0Box1181.Valid model_relativeHlawka320Band0Box1181 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box1181_0_valid,leaf_relativeHlawka320Band0Box1181_1_valid⟩,leaf_relativeHlawka320Band0Box1181_2_valid⟩,leaf_relativeHlawka320Band0Box1181_3_valid⟩,⟨leaf_relativeHlawka320Band0Box1181_4_valid,leaf_relativeHlawka320Band0Box1181_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box1181_6_valid,⟨leaf_relativeHlawka320Band0Box1181_7_valid,leaf_relativeHlawka320Band0Box1181_8_valid⟩⟩,leaf_relativeHlawka320Band0Box1181_9_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box1181_10_valid,leaf_relativeHlawka320Band0Box1181_11_valid⟩,leaf_relativeHlawka320Band0Box1181_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box1181 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box1181.orders model_relativeHlawka320Band0Box1181.signs := by
    simpa only [model_relativeHlawka320Band0Box1181,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box1181.orders model_relativeHlawka320Band0Box1181.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box1181.orders model_relativeHlawka320Band0Box1181.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box1181.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box1181_0_valid
    · exact cap_relativeHlawka320Band0Box1181_1_valid
    · exact cap_relativeHlawka320Band0Box1181_2_valid
    · exact cap_relativeHlawka320Band0Box1180_1_valid
    · exact cap_relativeHlawka320Band0Box1181_4_valid
    · exact cap_relativeHlawka320Band0Box1180_2_valid
    · exact cap_relativeHlawka320Band0Box1180_3_valid
    · exact cap_relativeHlawka320Band0Box1180_4_valid
  have hExtra : model_relativeHlawka320Band0Box1181.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box1181.extra.bound := by
    simp only [model_relativeHlawka320Band0Box1181,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box1181.signs i (model_relativeHlawka320Band0Box1181.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box1181 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0Box1181,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box1181 valid_relativeHlawka320Band0Box1181
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(259/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box1180 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0Box1181 p ha hb X h he ht

#print axioms solution
