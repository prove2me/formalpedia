-- Prove2me | solution 1 for Hlawka320.b1r56p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:45:01.996146+00:00
-- url     : https://prove2.me/submissions/b073860b-0e8b-4853-a7d8-eedfda2ce38c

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

def gridExponentsRelative417d128n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112921823582, 10112921823585), (10226232020545, 10226232020548), (10339928923708, 10339928923711),
  (10454010885740, 10454010885743), (10568476278775, 10568476278778), (10683323494040, 10683323494043), (10798550941485, 10798550941488),
  (10914157049431, 10914157049434), (11030140264226, 11030140264229), (11146499049901, 11146499049904), (11263231887849, 11263231887852),
  (11380337276502, 11380337276505), (11497813731018, 11497813731021), (11615659782980, 11615659782983), (11733873980098, 11733873980101),
  (11852454885921, 11852454885924), (11971401079554, 11971401079557), (12090711155385, 12090711155388), (12210383722815, 12210383722818),
  (12330417405999, 12330417406002), (12450810843588, 12450810843591), (12571562688480, 12571562688483), (12692671607581, 12692671607584),
  (12814136281561, 12814136281564), (12935955404626, 12935955404629), (13058127684293, 13058127684296), (13180651841164, 13180651841167),
  (13303526608712, 13303526608715), (13426750733071, 13426750733074), (13550322972829, 13550322972832), (13674242098824, 13674242098827),
  (13798506893950, 13798506893953), (13923116152960, 13923116152963), (14048068682282, 14048068682285), (14173363299831, 14173363299834),
  (14298998834830, 14298998834833), (14424974127633, 14424974127636), (14551288029552, 14551288029555), (14677939402690, 14677939402693),
  (14804927119772, 14804927119775), (14932250063987, 14932250063990), (15059907128825, 15059907128828), (15187897217927, 15187897217930),
  (15316219244928, 15316219244931), (15444872133312, 15444872133315), (15573854816265, 15573854816268), (15703166236531, 15703166236534),
  (15832805346274, 15832805346277), (15962771106939, 15962771106942), (16093062489121, 16093062489124), (16223678472430, 16223678472433),
  (16354618045364, 16354618045367), (16485880205179, 16485880205182), (16617463957773, 16617463957776), (16749368317556, 16749368317559),
  (16881592307336, 16881592307339), (17014134958198, 17014134958201), (17146995309396, 17146995309399), (17280172408233, 17280172408236),
  (17413665309957, 17413665309960), (17547473077648, 17547473077651), (17681594782115, 17681594782118), (17816029501792, 17816029501795),
  (17950776322632, 17950776322635), (18085834338013, 18085834338016), (18221202648633, 18221202648636), (18356880362418, 18356880362421),
  (18492866594424, 18492866594427), (18629160466748, 18629160466751), (18765761108431, 18765761108434), (18902667655372, 18902667655375),
  (19039879250240, 19039879250243), (19177395042386, 19177395042389), (19315214187756, 19315214187759), (19453335848812, 19453335848815),
  (19591759194446, 19591759194449), (19730483399900, 19730483399903), (19869507646690, 19869507646693), (20008831122524, 20008831122527),
  (20148453021225, 20148453021228), (20288372542660, 20288372542663), (20428588892663, 20428588892666), (20569101282962, 20569101282965),
  (20709908931110, 20709908931113), (20851011060410, 20851011060413), (20992406899853, 20992406899856), (21134095684041, 21134095684044),
  (21276076653129, 21276076653132), (21418349052754, 21418349052757), (21560912133971, 21560912133974), (21703765153191, 21703765153194),
  (21846907372115, 21846907372118), (21990338057677, 21990338057680), (22134056481982, 22134056481985), (22278061922242, 22278061922245),
  (22422353660725, 22422353660728), (22566930984689, 22566930984692), (22711793186334, 22711793186337), (22856939562738, 22856939562741),
  (23002369415806, 23002369415809), (23148082052216, 23148082052219), (23294076783365, 23294076783368), (23440352925315, 23440352925318),
  (23586909798745, 23586909798748), (23733746728895, 23733746728898), (23880863045521, 23880863045524), (24028258082841, 24028258082844),
  (24175931179490, 24175931179493), (24323881678471, 24323881678474), (24472108927108, 24472108927111), (24620612276996, 24620612276999),
  (24769391083963, 24769391083966), (24918444708015, 24918444708018), (25067772513302, 25067772513305), (25217373868065, 25217373868068),
  (25367248144600, 25367248144603), (25517394719209, 25517394719212), (25667812972164, 25667812972167), (25818502287664, 25818502287667),
  (25969462053790, 25969462053793), (26120691662472, 26120691662475), (26272190509445, 26272190509448), (26423957994209, 26423957994212),
  (26575993519994, 26575993519997), (26728296493723, 26728296493726), (26880866325967, 26880866325970), (27033702430919, 27033702430922),
  (27186804226349, 27186804226352)
]

def supportGridRelative417d128n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative417d128n128[i.val]!⟩

theorem supportGridValidRelative417d128n128 : supportGridRelative417d128n128.Valid (417/289:ℚ) (417/289:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (521/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (474439429127/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (820298813893/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2474439429127/2000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2474439429127/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(521/160:ℚ)) ⟨2474439429127, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14012794773421/10000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14012794773421/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(521/160:ℚ)) ⟨14012794773421, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (521/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(801404527/677300000:ℚ),(765615759/338650000:ℚ),(71317/100000:ℚ),(474439429127/2000000000000:ℚ),(820298813893/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(140761/50000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560160_0_valid : cap_relativeHlawka320Band1BoxCap560160_0.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560160_0) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560160_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994705474213/2000000000000:ℚ),(281299/100000000:ℚ),(2399333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560160_1_valid : cap_relativeHlawka320Band1BoxCap560160_1.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560160_1) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560160_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(140761/50000000:ℚ),(335107/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560160_2_valid : cap_relativeHlawka320Band1BoxCap560160_2.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560160_2) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560160_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973527368457/10000000000000:ℚ),(2399333/100000000:ℚ),(133937/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560160_3_valid : cap_relativeHlawka320Band1BoxCap560160_3.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560160_3) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560160_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(335107/25000000:ℚ),(335107/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560160_4_valid : cap_relativeHlawka320Band1BoxCap560160_4.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560160_4) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560160 : ChartReplay 128 53 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative417d128n128 (by decide) (417/289:ℚ) 7038127044823234849889739999789399468380975306516985839655312235992472798713377332542333891065778826138036331991429286426731776899507082988398865941903309142521423654264952735861825030249207958368681201343425449304230197942260560950613134853654504672521865185197627269582364208006462169992037868743710463062167621662557662613949775594654060834508913106078389790563767546511420439009548514952506333007133917624627684139509598314539159270548978290393394102971862204891277725216134511227081581109314639680663287332672829466662213118131721812383013911004643825652691354196254283547605974910633627785541502802357028818537659862150880022157031304614196557592419557449582594088322139585490925633142048482305541216431488953851267205934068254633824091890488958183108563777934193088255717820339773979370994404768038440007804470489286056258145669026661023377779208615662073787458699872824322266783529452955077431856519862184639198454287226107544667199512890188138790431270770438134608558002660117517983419230606647490498604182061139672843418205260550109892903137013954063998640311546638854598383509532317913629434149505513650784019832268540863226759579745758566726087423524989644216830145823911771364057968052223288032709314760472661852706284028908410245107386344646968023796324478386098381195458667338333289204776783561540714775894618108860353762870382785953895496825666107493761129 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560160_0,cap_relativeHlawka320Band1BoxCap560160_1,cap_relativeHlawka320Band1BoxCap560160_2,cap_relativeHlawka320Band1BoxCap560160_3,cap_relativeHlawka320Band1BoxCap560160_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560160_0 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3559225187047790912437551515899184221110809942351830172549309556462951084361212567956226038561516685578974819392740620241994670141697865981222938719430901146055721186868757598368200439191850866093037592817536759250209715632326063915689834103816448 (-694130709082322591665821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_1 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3553874235700061296527569612185432316232512752767729295525890655675733946648662690973689977298688513650527800699347415151784573965288125496224334529048713228735266621081931580864445604105167082455899596691070030255653425356662239912943323267842304 (-693087162949693787192529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_2 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3554790384417435482748087753275524807066072797954971232539495908693628897272460620915807119633369807396129371881589985694645487799161106961413595053081967937335957481702042605426690271183386555698637235029438962080249741530904829882982768416346242 (-2773063288278442389085671/677300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_3 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3557509553818686804221295208084074226236777766914570169760702595752621001092857009337031133977348801160174937642161410632180840893186997696561543405518796831897750954207867376940901081891186819692866006601544537793556262538176091833013215150366850 (-346898060994449435558211/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_4 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3558244285659009715935420356398982034170555371900214365496813507612920369113003671385274933613812092137665021389340476775010670444568561978470943176863319466753837347735005836064326460596154355722047755128529206990779751476437404166113971686719746 (-13878788275364788853229111/3386500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_5 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3559150692824047990898371008194003901871615208801344739011846069158547035628996947806980401849234198595291029675575371613829431758873442050265954404969419788024574138824819540098361436941505110919814984687969590941577064668193810177435260932702466 (-138823235935323754136733/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_6 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3558172969160895983667662671835454883855893232510819443069290451705490892955045668955708454775745143705765795271691584599231891817770424568759516848403160280517738721678476729030152571414593573574873991142777225847100593824107133726895797842980992 (-693925504043012993643321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_7 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3553443679924375947153132843003867861281120500489542634818318343092383216545073784449469797556947117384195774990373811300187044647871095566563356701953848615640007575722595738911694967704699683817658005677044131365105063216566795415804085165224064 (-693003181876530707762529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_8 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3551022435324230162357692036475532017810804451855558908643596676451068438361258524955027555144864524466486051797191608475697514138541269675755944230411144725995794639950039572066406120876223841748385719029322074318473136515946148926387682792288384 (-692530983525625061026899/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_9 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3556355752899416574448821911402513436438888161639369415366915346246526080834253760761120101075170647267670731819650003426154000231081752930702735950719051376714446272119380720778131109271359108900976733813845999108605664683326065195585200373129344 (-693571101552076169898321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560160_10 : ReplayLeaf 53 5 := (decodeReplayLeaf 16 3557182795064544203985196582881057355705708843889193499449596569038660199063980815744387917657611158755112468897629009208051330835720028967295933678760868466119241855401387141314005856809523790126242123597731896068704409491013337186617337184108803 (-138746477854453449653733/33865000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560160 : ChartTree 53 5 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560160_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560160_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560160_2))
          (.leaf leaf_relativeHlawka320Band1BoxCap560160_3))
        (.leaf leaf_relativeHlawka320Band1BoxCap560160_4))
      (.leaf leaf_relativeHlawka320Band1BoxCap560160_5))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560160_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560160_7))
          (.leaf leaf_relativeHlawka320Band1BoxCap560160_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560160_9))
      (.leaf leaf_relativeHlawka320Band1BoxCap560160_10))

private theorem support_relativeHlawka320Band1BoxCap560160 : ∀ j, ((model_relativeHlawka320Band1BoxCap560160.support j).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560160_0_valid : leaf_relativeHlawka320Band1BoxCap560160_0.Valid model_relativeHlawka320Band1BoxCap560160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560160_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_1_valid : leaf_relativeHlawka320Band1BoxCap560160_1.Valid model_relativeHlawka320Band1BoxCap560160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560160_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_2_valid : leaf_relativeHlawka320Band1BoxCap560160_2.Valid model_relativeHlawka320Band1BoxCap560160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560160_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_3_valid : leaf_relativeHlawka320Band1BoxCap560160_3.Valid model_relativeHlawka320Band1BoxCap560160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560160_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_4_valid : leaf_relativeHlawka320Band1BoxCap560160_4.Valid model_relativeHlawka320Band1BoxCap560160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560160_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_5_valid : leaf_relativeHlawka320Band1BoxCap560160_5.Valid model_relativeHlawka320Band1BoxCap560160 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560160_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_6_valid : leaf_relativeHlawka320Band1BoxCap560160_6.Valid model_relativeHlawka320Band1BoxCap560160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560160_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_7_valid : leaf_relativeHlawka320Band1BoxCap560160_7.Valid model_relativeHlawka320Band1BoxCap560160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560160_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_8_valid : leaf_relativeHlawka320Band1BoxCap560160_8.Valid model_relativeHlawka320Band1BoxCap560160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560160_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_9_valid : leaf_relativeHlawka320Band1BoxCap560160_9.Valid model_relativeHlawka320Band1BoxCap560160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560160_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560160_10_valid : leaf_relativeHlawka320Band1BoxCap560160_10.Valid model_relativeHlawka320Band1BoxCap560160 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560160) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560160_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560160 : tree_relativeHlawka320Band1BoxCap560160.Valid model_relativeHlawka320Band1BoxCap560160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560160_0_valid,leaf_relativeHlawka320Band1BoxCap560160_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560160_6_valid,leaf_relativeHlawka320Band1BoxCap560160_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560160_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560160 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560160.orders model_relativeHlawka320Band1BoxCap560160.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560160.orders model_relativeHlawka320Band1BoxCap560160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560160.orders model_relativeHlawka320Band1BoxCap560160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560160.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560160_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560160.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560160.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560160.signs i (model_relativeHlawka320Band1BoxCap560160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560160 p (521/160 : ℝ) (417/128:ℚ) (417/289:ℚ) supportGridRelative417d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative417d128n128,support_relativeHlawka320Band1BoxCap560160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560160 valid_relativeHlawka320Band1BoxCap560160
private def cap_relativeHlawka320Band1BoxCap560161_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(14737/25000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560161_0_valid : cap_relativeHlawka320Band1BoxCap560161_0.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560161_0) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560161_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499860890969/500000000000:ℚ),(504097/100000000:ℚ),(281499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560161_2_valid : cap_relativeHlawka320Band1BoxCap560161_2.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560161_2) (p:=(521/160:ℚ)) (caps:=![⟨(74983261/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560161_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994705474213/2000000000000:ℚ),(2399333/100000000:ℚ),(281299/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560161_5_valid : cap_relativeHlawka320Band1BoxCap560161_5.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560161_5) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560161_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(335107/25000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560161_6_valid : cap_relativeHlawka320Band1BoxCap560161_6.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560161_6) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560161_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973527368457/10000000000000:ℚ),(133937/10000000:ℚ),(2399333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560161_9_valid : cap_relativeHlawka320Band1BoxCap560161_9.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560161_9) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560161 : ChartReplay 128 97 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative417d128n128 (by decide) (417/289:ℚ) 404672116134528521370876189338468534022474343734110189380027521266390421959035726972494591407214284191805189462353564660487583228787436804458860128243415829537728040431229999762385875570116700218692373207218886311775462705396518559194628152911902251320755412442150280244908391175464284603016606965904533835717101938060721841552252520121539022463866506275934730774747201913147850798622167528278143264117240780848962654324109856769665316566089926485530466540401640935350617071809151335707257919347304610382282585987622850777312367108327124894535076002451531012859187010339178221157074391377931346347016285608621606802386333133753841191443444333056626961190398508456225072371261060976993097240052483586228839955415286093009966501385793814816216693831582890914721165771129956611336642256830772409564888813095088874837843092119604604478862877687839101109354279351971349967241108760486143752446108720795345174417417794896564260894563913054040946794810717528132732037167303313896213721374944934242334808118873318814562618812987139098057702597671431717312537942432734308089918087227174475474677852527896496115057943293645903114772514275345569556243104329199290597397050640273015177268348528512858609752689205207041556474529316677374851624714421392041454528102746415933672393948573705283114574587271663123026127873079263555008885844680574159486494190341455045307088618979302356731462683674777755872633052061903941236281595329294931995331976994221732224330646355594209408881006820391753513061141883290492918432949380575017052576490204019479646985913143448595729466994710365802325855423391954738830790224229667352107624678855897547942318997992176461041953265658313190956907543535488015547751262829798992039435383649133550229814284177888826563698029062814293509334154537029070701892158516363441454529469316184924691351840314826512061551260092751809381147409603305354690423323904279208535774251958483222572880382672835030381878467711239937847703900203820763861054218073636517976317268539418809672003165779024597223692250411730563357263933551113820822312955732068089507866144648278001354644730485586034821726825071747957526660703213220493621641016829272239557885445194720044943319805033516199343838745556577654406270993532906342031108248712942874271194714365429053858140368568185767802999566405915027002508459160228966633913285860976162319781652250760407555103429112412612384824261668654711454640262546108273302191856510051781439654934189171101656647889976494389768392500116636204259613336462444901387392560348271602653687225 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560161_0,cap_relativeHlawka320Band1BoxCap560160_0,cap_relativeHlawka320Band1BoxCap560161_2,cap_relativeHlawka320Band1BoxCap560160_1,cap_relativeHlawka320Band1BoxCap560160_2,cap_relativeHlawka320Band1BoxCap560161_5,cap_relativeHlawka320Band1BoxCap560161_6,cap_relativeHlawka320Band1BoxCap560160_3,cap_relativeHlawka320Band1BoxCap560160_4,cap_relativeHlawka320Band1BoxCap560161_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560161_0 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3559077891650845097956791774217115812527464371400250482451055354065580050097649433092452112279693972275300249801010318247983980829692566406200097978514666859024673831678108284079534944916233042591337696730499775526169302113081040271148866132783233 (-694101979441326775255821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_1 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3559066795658078125904220727367249255404024261360387038523394636692967927409216990131577002584177874961512709091139818635931929213586520167583737445086511194340173904414927589789943964305098432978602905316337293250772219300123250006159864728764674 (-347049904747408624457547/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_2 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3559225004719270710856162570691948338425304601539677835720372963723164389903377277719496783921451036491662610205342386319680918723994280334944399807527954450631080214519438182724526228659584416422471107137128890771271897727991353853689180399190274 (-694130664143696282024367/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_3 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3553910362793883120785312189065374491857081201836445058306530954169576283376723011745015753384061390177157853329455995909250585904134897583109295396006968031437598139507348743586649732789648121330931940696037839361988023841144859227628701943185665 (-693094198009107569657529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_4 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3559196483329411496433615424308725354470302269322803835004345780460118392618696105152384607449884376279470250967019105735533553600932704317961243485769582187660793865364920258460107008140715700870216972488728217027787417182785709834185433775194369 (-694125123786547196297529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_5 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3558099464720546246477155625029448901203086095833611901506013994996559336981165213400714537964402837981875898267340334949042826390136013264364089276572312097520973627779886394263341060315833396540659687911569907474012583650540828830320197662670976 (-693911171871764434135029/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_6 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3556972101436624054679116606503666190487159090866964431468273452333383078561935636279000542785328962317220930725503314756417762513207341477486934152813926714259245793630761359981858097511421660233105502540852158268267894727588952315944941790003328 (-69369129525455536260813/16932500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_7 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3555102270373760661276452460487519568857401947085812929478742330015184240769741817415892915303266565556762374083645464552209915051004558131764117721769006789931111386061187722006335036805832476131361561443961131343000616137912511611292306585272581 (-693326638375250051109237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_8 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3557826336598111168069119432720151897001543484370554376037659220108555602058243576467277162674468316638812229192387132305838331069665325564235965736561347594864805590917054865270330700215927142032009424001021891601220842528868059031092789966127361 (-693857896934554817635821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_9 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3557642835966550409486647838429740167829536029052304126162988861051567800998195170724787886492783324279129182385350865047577279491423864055573943929681699985314309084005665453022721668403153502500220266060513285582686907439166245891175231364382981 (-693822122043499514567529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_10 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3555323825572065480542885062447199952054024889823605448409282009089996350325747479764141889835896734815419521325163063404657376480379096831704458736256635905019715109939234548927959883838687067523357042869141789318046784194254221028687462863323398 (-138673970542379615873733/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_11 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3557878612789387865971364338760287103010681153748706235176531213758747837025272372463227980628459552592062812505986422592818580234969284110669367644628513135242534279251752026274794368858332279385284160936134440225724412825304996005028634296385666 (-693868100043210955533321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_12 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3556713273079516653022617868575950548776993919794673575189073580731260534912791981300261455032731420451572260760905933296786885841369446140280665724143693684448880941447551845313829151628842497449687090470778364189455863776318249134259606501978242 (-346820412950570791062357/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_13 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3555287698478243573506691068179367793240212531805980655817545907499669360858397535154918115934996481570481033132027513893566138637584494914839192221521629311571804782966690550586694409456382034407254181080382385084805954413636236811124623842128002 (-693362802607024788948321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560161_14 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3551743883229550058211622259559929219052642482736948724135860832508881688880254652060228896752850749818886793204567801861101813795817788068397990944653485784047172378083083491026533099416092871488522122641197055307362793157668119655058940527128706 (-138534335043763869155733/33865000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560161 : ChartTree 97 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560161_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560161_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560161_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560161_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap560161_4))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560161_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560161_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560161_7)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560161_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap560161_9)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560161_10))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560161_11)
          (.leaf leaf_relativeHlawka320Band1BoxCap560161_12))
        (.leaf leaf_relativeHlawka320Band1BoxCap560161_13))
      (.leaf leaf_relativeHlawka320Band1BoxCap560161_14))

private def supportIndex_relativeHlawka320Band1BoxCap560161 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560161_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560161.support (supportIndex_relativeHlawka320Band1BoxCap560161 0 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560161_through97 : ∀ j : Fin 33, ((model_relativeHlawka320Band1BoxCap560161.support (supportIndex_relativeHlawka320Band1BoxCap560161 64 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560161 : ∀ j, ((model_relativeHlawka320Band1BoxCap560161.support j).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560161 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560161_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560161 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560161_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560161_0_valid : leaf_relativeHlawka320Band1BoxCap560161_0.Valid model_relativeHlawka320Band1BoxCap560161 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560161_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_1_valid : leaf_relativeHlawka320Band1BoxCap560161_1.Valid model_relativeHlawka320Band1BoxCap560161 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560161_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_2_valid : leaf_relativeHlawka320Band1BoxCap560161_2.Valid model_relativeHlawka320Band1BoxCap560161 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560161_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_3_valid : leaf_relativeHlawka320Band1BoxCap560161_3.Valid model_relativeHlawka320Band1BoxCap560161 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560161_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_4_valid : leaf_relativeHlawka320Band1BoxCap560161_4.Valid model_relativeHlawka320Band1BoxCap560161 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560161_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_5_valid : leaf_relativeHlawka320Band1BoxCap560161_5.Valid model_relativeHlawka320Band1BoxCap560161 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560161_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_6_valid : leaf_relativeHlawka320Band1BoxCap560161_6.Valid model_relativeHlawka320Band1BoxCap560161 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560161_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_7_valid : leaf_relativeHlawka320Band1BoxCap560161_7.Valid model_relativeHlawka320Band1BoxCap560161 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560161_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_8_valid : leaf_relativeHlawka320Band1BoxCap560161_8.Valid model_relativeHlawka320Band1BoxCap560161 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560161_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_9_valid : leaf_relativeHlawka320Band1BoxCap560161_9.Valid model_relativeHlawka320Band1BoxCap560161 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560161_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_10_valid : leaf_relativeHlawka320Band1BoxCap560161_10.Valid model_relativeHlawka320Band1BoxCap560161 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560161_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_11_valid : leaf_relativeHlawka320Band1BoxCap560161_11.Valid model_relativeHlawka320Band1BoxCap560161 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560161_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_12_valid : leaf_relativeHlawka320Band1BoxCap560161_12.Valid model_relativeHlawka320Band1BoxCap560161 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560161_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_13_valid : leaf_relativeHlawka320Band1BoxCap560161_13.Valid model_relativeHlawka320Band1BoxCap560161 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560161_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560161_14_valid : leaf_relativeHlawka320Band1BoxCap560161_14.Valid model_relativeHlawka320Band1BoxCap560161 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560161) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560161_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560161 : tree_relativeHlawka320Band1BoxCap560161.Valid model_relativeHlawka320Band1BoxCap560161 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560161_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560161_1_valid,leaf_relativeHlawka320Band1BoxCap560161_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560161_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560161_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560161_5_valid,leaf_relativeHlawka320Band1BoxCap560161_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560161_7_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560161_8_valid,leaf_relativeHlawka320Band1BoxCap560161_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560161_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560161_11_valid,leaf_relativeHlawka320Band1BoxCap560161_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560161_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560161_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560161 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560161.orders model_relativeHlawka320Band1BoxCap560161.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560161,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560161.orders model_relativeHlawka320Band1BoxCap560161.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560161.orders model_relativeHlawka320Band1BoxCap560161.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560161.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560161_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560161.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560161.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560161,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560161.signs i (model_relativeHlawka320Band1BoxCap560161.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560161 p (521/160 : ℝ) (417/128:ℚ) (417/289:ℚ) supportGridRelative417d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative417d128n128,support_relativeHlawka320Band1BoxCap560161,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560161 valid_relativeHlawka320Band1BoxCap560161
private def model_relativeHlawka320Band1BoxCap560162 : ChartReplay 128 67 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative417d128n128 (by decide) (417/289:ℚ) 1928667517522500838132606978565233700755767744955299568742782177423265450688944529911535492062110742228664385745524313068523699295947390161106751373802624184924927734682924847489747367682231092056019506166499724323964059388009415537357132315907207578678861977694797806748401245534241985531791647242866865912064648149709882661220140524439132532028494585138934642796904674790054590379396685652569263899367597144999100906914175241376566037836056165374123130775066728768693517600831969259065674761323425886330989645821624534889404933891267037084853160106645871812036226339397945370016292757330274845189966467442249939459742293006161324698737910294183003030045618178502439997130613024291987988821222370055504179307103537056656140917083113481445393529046864530269606933965661028625032634589138592410229103996471723357039673475968922387461444561335720390202716670280506984321887896665092992630225887047448404439650633791244830412346259844806978958737867922355939368981173943746218750583018069430799777697641574327120515136028111720819286505229308026591220433304723084910850470044090337710575962693069595056963824191528739410617968532803813658409500895425445897595794795139274935409783727219447037961680668529815511482188796148785398979952369723538857517186638909441590113542050873406653201100831827157482384358326068500249083854808460972689188736611607455829938150568362207124686487756082613939616907646785149476003794582339405320660919969475713322806239711422443066007152897524021934518029799864238366583214887314912079147875739644777741133357802595779674215817100118970740282149482948620503826012815383061470429718982373308223012778173839380909447641542183117932162470444921371663361381707990855282721614213459402490495612109140618466817684 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560161_0,cap_relativeHlawka320Band1BoxCap560160_0,cap_relativeHlawka320Band1BoxCap560161_2,cap_relativeHlawka320Band1BoxCap560160_1,cap_relativeHlawka320Band1BoxCap560161_5,cap_relativeHlawka320Band1BoxCap560160_2,cap_relativeHlawka320Band1BoxCap560161_6,cap_relativeHlawka320Band1BoxCap560160_3,cap_relativeHlawka320Band1BoxCap560161_9,cap_relativeHlawka320Band1BoxCap560160_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560162_0 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3559140248004565471918847208460752239658010720413182526099876424378439784942395896051398443404178537348256361682864864514241636213032582009332240872071369405885656780570688854415660795461846494459327903881825209909876816863392720645270263398801537 (-694114146155309690890821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_1 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3558996260567905401372775645151714914990134034164359968226770673062079022704977623287868563119696434520757111206750356852786703527454491183410883168824545218268157299674522040556980605423217230958265814790703936452154080892257411099020671251759362 (-694086058719207621738987/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_2 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3559137539123702042150359332493774011168340063220435486807789324179487571167043524262180205188701357537551797331299348730421423091875019183795102285910349546501923256420876295196542796249876266263451360019064932396375287877356683338088569576997122 (-694113610370036325809367/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_3 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3553562115321353133848575871486854081950267774038910988260761286836397407298979770156057097829397143069760666515587837461572001888166805847053558933374021534158461269447794999953754688126790219493895905057254165241802926450397186504657644888637697 (-693026275131934557400029/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_4 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3559040670585905318760994799978325795261025196917577222681564213466601333475972419119700395362145294265978752171493425251457667937973893759581075392539825996031742351682734582328596554964127257604771509222989321208327195508433160830976402779914497 (-694094715782015096005029/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_5 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3557552921959432382951250434284351978897336136680882172164367266406863988858967439679440402375502632985361073638740230577603652917637196922696365503337708149068758159147399289536824611559421813645519946356149017995211573849932967374759910850535554 (-693804580817170572212529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_6 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3558637307806578812368902795880804587255084622975692974102921765424641162063364299337526906361274674853528397511500458197608978298034226078877622326609307467616036723212159117874107326904089319954828551621502806271156960080914597461437170135712005 (-694016056525252275466107/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_7 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3556854838151558511563711366371715173963313750950722642811142133801082543836097858591627587526007746291546846821092463963800465685915299847008819977553971063088882699183871225378150446654379626477436446298824166366365386219580641192829628562915589 (-138733687024560640471233/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_8 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3558224516038093715930249004995171986767039239934739952452294590530163836919338387077612529655531288995458821280558780881891933290218214753269642503014149651129679600028655159070960520321647755300076180253596508868686770567301272998924575914082432 (-693935559348049326108321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_9 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3551752114059865572120081954816930826412546593178401459084745488608195091579611068163754158478501423658019004718387762905385206289681748989406807968586772756304044835323367115303307778321852720126710006241842409960684735348473107800714399287201920 (-692673292132061087980029/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_10 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3557151981544723860876876164356259717397843998840023454650662191915578847659326322509903009248180608990739043649563740480681821773885826283367951260050685020939524877179222073425858161162829264908894465652240855187072740039768355445955758033756288 (-346863196627198175306961/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_11 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3555255478424128414162206625506485245012306643588916644114143395549038470629334560707619499418536716873950974901785618513384541800590362879450576264018641845322590851722899328562366792404347731108006142560358148091463017075963872813000471715766400 (-693356527355814379435821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560162_12 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3556111615011606323006271729150641578470967366308090879897787351200226303810558544063784747826291334769867850857253696272483549609362990103087866170338828567089914491162333222976537925067058156160473322377534529020486275706404284959338338068521088 (-138704698612223600984733/33865000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560162 : ChartTree 67 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560162_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560162_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560162_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560162_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap560162_4))
          (.leaf leaf_relativeHlawka320Band1BoxCap560162_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560162_6))
      (.leaf leaf_relativeHlawka320Band1BoxCap560162_7))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560162_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560162_9))
          (.leaf leaf_relativeHlawka320Band1BoxCap560162_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560162_11))
      (.leaf leaf_relativeHlawka320Band1BoxCap560162_12))

private def supportIndex_relativeHlawka320Band1BoxCap560162 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560162_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560162.support (supportIndex_relativeHlawka320Band1BoxCap560162 0 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560162_through67 : ∀ j : Fin 3, ((model_relativeHlawka320Band1BoxCap560162.support (supportIndex_relativeHlawka320Band1BoxCap560162 64 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560162 : ∀ j, ((model_relativeHlawka320Band1BoxCap560162.support j).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560162 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560162_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560162 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560162_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560162_0_valid : leaf_relativeHlawka320Band1BoxCap560162_0.Valid model_relativeHlawka320Band1BoxCap560162 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560162_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_1_valid : leaf_relativeHlawka320Band1BoxCap560162_1.Valid model_relativeHlawka320Band1BoxCap560162 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560162_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_2_valid : leaf_relativeHlawka320Band1BoxCap560162_2.Valid model_relativeHlawka320Band1BoxCap560162 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560162_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_3_valid : leaf_relativeHlawka320Band1BoxCap560162_3.Valid model_relativeHlawka320Band1BoxCap560162 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560162_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_4_valid : leaf_relativeHlawka320Band1BoxCap560162_4.Valid model_relativeHlawka320Band1BoxCap560162 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560162_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_5_valid : leaf_relativeHlawka320Band1BoxCap560162_5.Valid model_relativeHlawka320Band1BoxCap560162 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560162_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_6_valid : leaf_relativeHlawka320Band1BoxCap560162_6.Valid model_relativeHlawka320Band1BoxCap560162 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560162_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_7_valid : leaf_relativeHlawka320Band1BoxCap560162_7.Valid model_relativeHlawka320Band1BoxCap560162 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560162_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_8_valid : leaf_relativeHlawka320Band1BoxCap560162_8.Valid model_relativeHlawka320Band1BoxCap560162 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560162_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_9_valid : leaf_relativeHlawka320Band1BoxCap560162_9.Valid model_relativeHlawka320Band1BoxCap560162 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560162_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_10_valid : leaf_relativeHlawka320Band1BoxCap560162_10.Valid model_relativeHlawka320Band1BoxCap560162 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560162_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_11_valid : leaf_relativeHlawka320Band1BoxCap560162_11.Valid model_relativeHlawka320Band1BoxCap560162 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560162_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560162_12_valid : leaf_relativeHlawka320Band1BoxCap560162_12.Valid model_relativeHlawka320Band1BoxCap560162 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560162) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560162_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560162 : tree_relativeHlawka320Band1BoxCap560162.Valid model_relativeHlawka320Band1BoxCap560162 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560162_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560162_1_valid,leaf_relativeHlawka320Band1BoxCap560162_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560162_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560162_8_valid,leaf_relativeHlawka320Band1BoxCap560162_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560162_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560162 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560162.orders model_relativeHlawka320Band1BoxCap560162.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560162,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560162.orders model_relativeHlawka320Band1BoxCap560162.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560162.orders model_relativeHlawka320Band1BoxCap560162.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560162.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560161_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560161_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560160_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560162.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560162.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560162,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560162.signs i (model_relativeHlawka320Band1BoxCap560162.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560162 p (521/160 : ℝ) (417/128:ℚ) (417/289:ℚ) supportGridRelative417d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative417d128n128,support_relativeHlawka320Band1BoxCap560162,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560162 valid_relativeHlawka320Band1BoxCap560162
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (521/160 : ℝ)≤p) (hb : p≤(417/128 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560160 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560161 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560162 p ha hb X h he ht

#print axioms solution
