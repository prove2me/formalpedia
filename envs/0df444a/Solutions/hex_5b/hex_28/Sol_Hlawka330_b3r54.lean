-- Prove2me | solution 1 for Hlawka330.b3r54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:44:04.292078+00:00
-- url     : https://prove2.me/submissions/860db09e-0af5-40a4-9987-5f3dc9f82849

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

def gridExponentsRelative279d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219749956070, 10219749956073), (10440863269732, 10440863269735), (10663327549690, 10663327549693),
  (10887130701116, 10887130701119), (11112260914282, 11112260914285), (11338706653794, 11338706653797), (11566456648382, 11566456648385),
  (11795499881202, 11795499881205), (12025825580632, 12025825580635), (12257423211518, 12257423211521), (12490282466848, 12490282466851),
  (12724393259829, 12724393259832), (12959745716335, 12959745716338), (13196330167715, 13196330167718), (13434137143927, 13434137143930),
  (13673157366994, 13673157366997), (13913381744745, 13913381744748), (14154801364845, 14154801364848), (14397407489078, 14397407489081),
  (14641191547887, 14641191547890), (14886145135141, 14886145135144), (15132260003131, 15132260003134), (15379528057771, 15379528057774),
  (15627941353998, 15627941354001), (15877492091364, 15877492091367), (16128172609805, 16128172609808), (16379975385578, 16379975385581),
  (16632893027358, 16632893027361), (16886918272494, 16886918272497), (17142043983407, 17142043983410), (17398263144119, 17398263144122),
  (17655568856927, 17655568856930), (17913954339194, 17913954339197), (18173412920256, 18173412920259), (18433938038454, 18433938038457),
  (18695523238261, 18695523238264), (18958162167523, 18958162167526), (19221848574795, 19221848574798), (19486576306766, 19486576306769),
  (19752339305784, 19752339305787), (20019131607459, 20019131607462), (20286947338350, 20286947338353), (20555780713734, 20555780713737),
  (20825626035446, 20825626035449), (21096477689794, 21096477689797), (21368330145539, 21368330145542), (21641177951948, 21641177951951),
  (21915015736903, 21915015736906), (22189838205075, 22189838205078), (22465640136156, 22465640136159), (22742416383147, 22742416383150),
  (23020161870694, 23020161870697), (23298871593487, 23298871593490), (23578540614697, 23578540614700), (23859164064471, 23859164064474),
  (24140737138459, 24140737138462), (24423255096403, 24423255096406), (24706713260749, 24706713260752), (24991107015318, 24991107015321),
  (25276431804003, 25276431804006), (25562683129506, 25562683129509), (25849856552121, 25849856552124), (26137947688537, 26137947688540),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative279d80n64[i.val]!⟩

theorem supportGridValidRelative279d80n64 : supportGridRelative279d80n64.Valid (279/199:ℚ) (279/199:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0540_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_0_valid : cap_relativeHlawka330Band3Box0540_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_1_valid : cap_relativeHlawka330Band3Box0540_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_2_valid : cap_relativeHlawka330Band3Box0540_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_2) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_3_valid : cap_relativeHlawka330Band3Box0540_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_4_valid : cap_relativeHlawka330Band3Box0540_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_5_valid : cap_relativeHlawka330Band3Box0540_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_5) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_6_valid : cap_relativeHlawka330Band3Box0540_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_6) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_7_valid : cap_relativeHlawka330Band3Box0540_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_7) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0540_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0540_8_valid : cap_relativeHlawka330Band3Box0540_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0540_8) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0540 : ChartReplay 64 87 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 58476599855561582797452991294204836769719597312300933027490709862119735826057465808290880029626060544991140876622535956592361449502100783328284032345044373997897845280851525214351795118464406750919550606077040117273011483417007171420153630387726899292972848923719722458924264819718636716179466235899565898176450154639112851766266161931455002909164453102653539912214012474546172474880880189495643730146918159765484109189316436958837436298994950607870123462539583116688983484605869296836511300468812640681982769119810038477956151259851231264854390874687020117497734991277667709577959687092303686717587153901778204324321884908576590006316770946051570119713436594943028485321176031485614952318869139415012967206414512957044971464558266148234024766631328852376526609600624139465151626964371246523120801266236433550866454780574580429263532364401311550119707881358207563423123866966625070522995493361125681876754274657011973714631380250671923184013773505445020373715878533023236078553025680407909025125975450944823785128314464495490142525543286576848524301288739908523302368750179691498774111139843011999343857801193790129483074255464196116896622925536201612780656330032041441930121570649008346798264972859143933153394234902480084041098396333026628531581872192030473435604761894475864360853935879304501436888186568695198180402235347539830883820176823941705356066077827700224655887121109950789775219339382847816930325307265413311640170994214785932096579586550484970310659204481096706889262632784437390727933780268172281223440225603714822953218171026102058388016872400189161526951777903304752592869132594016252115877714591900013594106077115569401280864815846518667554477898697304300476814606105875257268415924436117274500122868774354040140199176187549307184725982523074992426446492378333182084380881578439893698557186343611906465868832971912241508511150712182882517785631684340669663499471640086533690484633035258276326889965892310114381940062394747081964697982035544118907845266654463485097938010787653805589408100734711653598216614290561747562786857490857490207587710553749900148338803144245100945678922925890590046366736582665291589100059814932248464092510786713113862904650722840835961155989205798624296503459607740004302598596749230013223810577543097759415 j.val
  caps := ![cap_relativeHlawka330Band3Box0540_0,cap_relativeHlawka330Band3Box0540_1,cap_relativeHlawka330Band3Box0540_2,cap_relativeHlawka330Band3Box0540_3,cap_relativeHlawka330Band3Box0540_4,cap_relativeHlawka330Band3Box0540_5,cap_relativeHlawka330Band3Box0540_6,cap_relativeHlawka330Band3Box0540_7,cap_relativeHlawka330Band3Box0540_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0540_0 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3976047275366238358455614711006048818265131973446608617914188906682523737975571851307682117825900738523456799261513256803363752942348858203474851770168784069195506520703008058176436849684393923849400015745255052392035757700364716974206051204415617 (-1830074968698679458809661/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_1 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975965331720121749835900611813551407299226352893956543881148521713957934282642151997666682630240208973760922927828411256746839869567375509602220092020127548519951845201013772834790951401111103588207483848535826065618946836895715797282541358895233 (-146402981941281143349/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_2 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975972807189428054122077163942663535867568656695709236310582606095538629696528159955744905561552225038277737988549579986522928932649128141569755702330665093614410439146121693252042183748012580331753880059810880996241570560597090700457707013841025 (-457510174585581041814213/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_3 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975992290294098489341645038361617931671768466700124286282822223309828915528534080113258196325776631097809137987154131832932296214192611188408517122991968181913421712981083992894237829311135393310019677241129446478158860602853249575132485553373313 (-1830049666830336228472161/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_4 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975899328796009561558678150274361709478821921722112553309958234926508969804924482761608522207012901486121885289156413673742753779208315287478866477819594244390363081128475754627169874720575435463896711591177564432801453384235868140365262144733313 (-457501729700616792135081/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_5 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3959251667027863916220571064381556795285003822443254869675935599819549215520147573050957158878110056612496610131475958280288667931855847674123440461581580417827066202694811123686325131486780896558224889607243147324283001630227435256350055791210625 (-227793049791238276937853/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_6 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975859737460314037165788528375577399095849299810036360083317604069200942226988588934978832920399091770810524943643461235332576745739573140332108175148564145744351492217316601050316292833976689089596155161580240041309755577025940393492617969127555 (-1829988666769248742597161/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_7 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975939857821234098636549721435327660848186799717279849726174884406829412301682473786163046167312242550421745268442384147035882583434505067899168905729454518859255506070232028428393300419963035691756482248518390966762475337525763544712984762171523 (-457506387053913428229537/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_8 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3976506899517342685350113148571459530308175347483110669584021174134590591048843112951966459738068844184567080792072432872366107930635410140030819710521042478992959120019521104911487102624044462146184576554872649009604842711316090315956943958155528 (-3660573134944931938912911/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_9 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3976582513759134224033576700076996884202798711270380450514981728654382186349576816413416804709080946930669538241528358379449084822319086348650026601974017919859713563716013947253484052706692174035968411463161000983542681518898756319525933722214664 (-457580338839335028239919/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_10 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3977030234462598054861442519205400614893127314107132326477456758675224793158969781686003771345907603038802341892798012874705844690863909509451035352965306929333929669297835899151802582720949249298232096989800483200354187541226411501352345831936128 (-457631854432186825777419/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_11 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975837363146260012830773357157332701905845365757840969795990813332265883290047518261737380498924569842401634698713452193775028217573178054193855172571979938406717855741595088299587153501483424953493325241986714613103086712118771369672316003393800 (-3659956818770745441637911/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_12 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3975908940113687747383415633201355847980815751915387238835555958107683986220488291982028078309020156513424247358837570824426142829350188703523986392060537425882330708090782340711821403310382555232349605084162926807836608383436932944848696058159368 (-146400905148774423543/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0540_13 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3973685860567469757942210033936531565927476811779753091861587228182193312674180043833738159689018611705130469109563295337343372636467932457070220219601675732355721357125408551094411336723817460840158631251416399730760172384820656927557969587577093 (-5852761857501144057/1278800000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0540 : ChartTree 87 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0540_0)
            (.leaf leaf_relativeHlawka330Band3Box0540_1))
          (.leaf leaf_relativeHlawka330Band3Box0540_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0540_3)
          (.leaf leaf_relativeHlawka330Band3Box0540_4)))
      (.leaf leaf_relativeHlawka330Band3Box0540_5))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0540_6)
            (.leaf leaf_relativeHlawka330Band3Box0540_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0540_8)
            (.leaf leaf_relativeHlawka330Band3Box0540_9)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0540_10)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0540_11)
            (.leaf leaf_relativeHlawka330Band3Box0540_12))))
      (.leaf leaf_relativeHlawka330Band3Box0540_13))

private def supportIndex_relativeHlawka330Band3Box0540 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0540_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0540.support (supportIndex_relativeHlawka330Band3Box0540 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0540_through87 : ∀ j : Fin 23, ((model_relativeHlawka330Band3Box0540.support (supportIndex_relativeHlawka330Band3Box0540 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0540 : ∀ j, ((model_relativeHlawka330Band3Box0540.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0540 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0540_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0540 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0540_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0540_0_valid : leaf_relativeHlawka330Band3Box0540_0.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0540_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_1_valid : leaf_relativeHlawka330Band3Box0540_1.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0540_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_2_valid : leaf_relativeHlawka330Band3Box0540_2.Valid model_relativeHlawka330Band3Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0540_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_3_valid : leaf_relativeHlawka330Band3Box0540_3.Valid model_relativeHlawka330Band3Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0540_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_4_valid : leaf_relativeHlawka330Band3Box0540_4.Valid model_relativeHlawka330Band3Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0540_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_5_valid : leaf_relativeHlawka330Band3Box0540_5.Valid model_relativeHlawka330Band3Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0540_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_6_valid : leaf_relativeHlawka330Band3Box0540_6.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0540_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_7_valid : leaf_relativeHlawka330Band3Box0540_7.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0540_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_8_valid : leaf_relativeHlawka330Band3Box0540_8.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0540_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_9_valid : leaf_relativeHlawka330Band3Box0540_9.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0540_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_10_valid : leaf_relativeHlawka330Band3Box0540_10.Valid model_relativeHlawka330Band3Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0540_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_11_valid : leaf_relativeHlawka330Band3Box0540_11.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0540_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_12_valid : leaf_relativeHlawka330Band3Box0540_12.Valid model_relativeHlawka330Band3Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0540_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0540_13_valid : leaf_relativeHlawka330Band3Box0540_13.Valid model_relativeHlawka330Band3Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0540_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0540 : tree_relativeHlawka330Band3Box0540.Valid model_relativeHlawka330Band3Box0540 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0540_0_valid,leaf_relativeHlawka330Band3Box0540_1_valid⟩,leaf_relativeHlawka330Band3Box0540_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0540_3_valid,leaf_relativeHlawka330Band3Box0540_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0540_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0540_6_valid,leaf_relativeHlawka330Band3Box0540_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0540_8_valid,leaf_relativeHlawka330Band3Box0540_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0540_10_valid,⟨leaf_relativeHlawka330Band3Box0540_11_valid,leaf_relativeHlawka330Band3Box0540_12_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0540_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0540 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0540.orders model_relativeHlawka330Band3Box0540.signs := by
    simpa only [model_relativeHlawka330Band3Box0540,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0540.orders model_relativeHlawka330Band3Box0540.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0540.orders model_relativeHlawka330Band3Box0540.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0540.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0540_0_valid
    · exact cap_relativeHlawka330Band3Box0540_1_valid
    · exact cap_relativeHlawka330Band3Box0540_2_valid
    · exact cap_relativeHlawka330Band3Box0540_3_valid
    · exact cap_relativeHlawka330Band3Box0540_4_valid
    · exact cap_relativeHlawka330Band3Box0540_5_valid
    · exact cap_relativeHlawka330Band3Box0540_6_valid
    · exact cap_relativeHlawka330Band3Box0540_7_valid
    · exact cap_relativeHlawka330Band3Box0540_8_valid
  have hExtra : model_relativeHlawka330Band3Box0540.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0540.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0540,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0540.signs i (model_relativeHlawka330Band3Box0540.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0540 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0540,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0540 valid_relativeHlawka330Band3Box0540
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0540 p ha hb X h he ht

#print axioms solution
