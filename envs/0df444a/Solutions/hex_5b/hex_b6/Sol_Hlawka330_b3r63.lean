-- Prove2me | solution 1 for Hlawka330.b3r63
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:48:32.386985+00:00
-- url     : https://prove2.me/submissions/cf2c121b-eb11-421e-a8f7-e5129b719b34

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

def gridExponentsRelative223d64n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219830079723, 10219830079726), (10441025734979, 10441025734982), (10663574564763, 10663574564766),
  (10887464464675, 10887464464678), (11112683615553, 11112683615556), (11339220472701, 11339220472704), (11567063755678, 11567063755681),
  (11796202438596, 11796202438599), (12026625740915, 12026625740918), (12258323118682, 12258323118685), (12491284256208, 12491284256211),
  (12725499058137, 12725499058140), (12960957641894, 12960957641897), (13197650330493, 13197650330496), (13435567645663, 13435567645666),
  (13674700301307, 13674700301310), (13915039197237, 13915039197240), (14156575413202, 14156575413205), (14399300203173, 14399300203176),
  (14643204989875, 14643204989878), (14888281359558, 14888281359561), (15134521056986, 15134521056989), (15381915980636, 15381915980639),
  (15630458178103, 15630458178106), (15880139841681, 15880139841684), (16130953304137, 16130953304140), (16382891034642, 16382891034645),
  (16635945634869, 16635945634872), (16890109835249, 16890109835252), (17145376491359, 17145376491362), (17401738580461, 17401738580464),
  (17659189198166, 17659189198169), (17917721555227, 17917721555230), (18177328974444, 18177328974447), (18438004887694, 18438004887697),
  (18699742833059, 18699742833062), (18962536452062, 18962536452065), (19226379487004, 19226379487007), (19491265778387, 19491265778390),
  (19757189262440, 19757189262443), (20024143968717, 20024143968720), (20292124017785, 20292124017788), (20561123618993, 20561123618996),
  (20831137068307, 20831137068310), (21102158746228, 21102158746231), (21374183115770, 21374183115773), (21647204720509, 21647204720512),
  (21921218182697, 21921218182700), (22196218201428, 22196218201431), (22472199550875, 22472199550878), (22749157078570, 22749157078573),
  (23027085703750, 23027085703753), (23305980415744, 23305980415747), (23585836272416, 23585836272419), (23866648398654, 23866648398657),
  (24148411984903, 24148411984906), (24431122285745, 24431122285748), (24714774618521, 24714774618524), (24999364361987, 24999364361990),
  (25284886955022, 25284886955025), (25571337895362, 25571337895365), (25858712738377, 25858712738380), (26147007095878, 26147007095881),
  (26436216634964, 26436216634967)
]

def supportGridRelative223d64n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative223d64n64[i.val]!⟩

theorem supportGridValidRelative223d64n64 : supportGridRelative223d64n64.Valid (223/159:ℚ) (223/159:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (557/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (137696633399/625000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (301478895041/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (762696633399/625000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(762696633399/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(557/160:ℚ)) ⟨762696633399, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13710540609589/10000000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13710540609589/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(557/160:ℚ)) ⟨13710540609589, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (557/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4864458283/3843300000:ℚ),(6735311427/3202750000:ℚ),(727283/1000000:ℚ),(137696633399/625000000000:ℚ),(301478895041/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0630_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(82477/50000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_0_valid : cap_relativeHlawka330Band3Box0630_0.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_0) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(164869/100000000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_1_valid : cap_relativeHlawka330Band3Box0630_1.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_1) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(82477/50000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_2_valid : cap_relativeHlawka330Band3Box0630_2.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_2) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(334483/20000000:ℚ),(164869/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_3_valid : cap_relativeHlawka330Band3Box0630_3.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_3) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_4_valid : cap_relativeHlawka330Band3Box0630_4.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_4) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(334483/20000000:ℚ),(114777/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_5_valid : cap_relativeHlawka330Band3Box0630_5.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_5) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_6_valid : cap_relativeHlawka330Band3Box0630_6.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_6) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0630_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(114777/12500000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0630_7_valid : cap_relativeHlawka330Band3Box0630_7.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0630_7) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0630 : ChartReplay 64 55 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative223d64n64 (by decide) (223/159:ℚ) 42901542633419247506055717013903641742122794538703495241977701986613426500006005812042639181537418753032600294314772698305161677490920245711976256524188484526217958132735744320309922711166856058914967325643245222453711369320191910803645436912447875732437082761882409285149742618735116047143859722929208319054389204027285541310623578589888306978173632033446175606685919879875141044953276260365156967001385048153812319297171105592477303108078308719424561812610509935665172238425403399936456447075903928269109253002024057830250839516416804913561599091121677832948339270238356764528520992785262531698896778643672191264680447283855042757143872753978868855118808810726934862980914463223400742891051629225440315765275416507092260244916902426016666560805303550046131637802365621681587729162939453308479107054112602436279105634816492563766986951961652777284412721014106831811670626974304321009490477539177776888053449890713530935792715298813057370119421960452838636903468611134440281104795977042844124402046159489418270575628018711816708530189461329266087099800547956760593880394742441695495433756855100976645976789906314811400247216231694910284405321505550693403672656196525603492228519320598114488706243448084849608557613043540239069185337479258405578233012517239548662936630828246144936130616012738175200305681465657431363194056807230972393855711353136920992513684014416180321339769206110040381098224526386472148307486592313080587 j.val
  caps := ![cap_relativeHlawka330Band3Box0630_0,cap_relativeHlawka330Band3Box0630_1,cap_relativeHlawka330Band3Box0630_2,cap_relativeHlawka330Band3Box0630_3,cap_relativeHlawka330Band3Box0630_4,cap_relativeHlawka330Band3Box0630_5,cap_relativeHlawka330Band3Box0630_6,cap_relativeHlawka330Band3Box0630_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0630_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3988578063348434186430688290481554072318194071710926359790968126317241296470449301763044253459417959186378875164967411456678944466191828165574220157190874128123613222192511255433095023903623403168018867786182922021569949115680057897553604642234624 (-2942631168327815481202361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3984644299490074309780874033567747592891766605005089232144472993982748375824297039967681489952720527261885738234701281721745764856462665144426144809787894117699431060261503018169348785487962767614168929860666843517595282731916279568711075036029184 (-1469864498891014281812361/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982120091370190358570162133763487332129383306040813014384841440966260937770256692150364307709976079946059467782726699135569601300928104972167485631471833061886784147153533976964513993943078542934366947762707451810238425883347333947777615364776192 (-2937866741292880851582361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3988193167843455093649681098221220813231244068616398665411914041073138631795723896970993294319186028966287289898786007914839935825752334075037124238802960078261094886669863361480709508478460607202725046231375190989074730131876875831653972792918144 (-294234720808563149289/64055000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3982166637236563565814986025325162171135132841730567171206195161292943924810771864068397933918454482619480218050114554753031231306733488437737160273222527358544360505215637307983484857410500282573064844658092981143342904378391919243601788873892099 (-2937901030907627163509721/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3988259665659264416773959025564381900627509954181922487824691620208667709169433599360544458965277750415322814034839252115430542767392244712795310538637351663237508931375727445617823092141595225451170500801583310332063169400367034863184745350979844 (-735599066268314598975357/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3987959422681264905675571170806034881865705534405568497044641862918727902125321541037302936181940311521687715760791612862158788913944345928549629569742166002440441545856618232480439847711954314131197841772536302478544048233423719836452284070781188 (-2942174777434629306340093/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3988502032355740030718711294798729616620487883575732635243095638806810952266116403241143454890595248068153904440072860330747686169267575151994056218567654379723322769434261479294552570474981067706861583948918128296723767303968417103572159915602050 (-735643768354306339540567/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3984261696115056821929557699390903252655806982687771518615970772470725938844872596293822754874314438806306436325699512570680428741002186606041489164913593759237221986369556739741804324229776608591370792460827758706804058952663939984968896901263490 (-2939446728235912450135093/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3985793177539314687192591763842283534919258176167188712573276525086703913988381962002949756842430398739486362331626661060761392395701960137319388447200980148877269126266276885354847663878972012986023551164836586343308274247000931304935657939701890 (-2940576567945058701105093/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0630_10 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3987344089974380947112692225979547363271577922715781528062003149440463894018238545666705242145726943603004847565570180321752659181438474561048416325490156988129882186201830886589170679206522663347557947298124128717320256248188708363455597631594626 (-73543020108238316391/16013750000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0630 : ChartTree 55 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0630_0)
              (.leaf leaf_relativeHlawka330Band3Box0630_1))
            (.leaf leaf_relativeHlawka330Band3Box0630_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0630_3)
            (.leaf leaf_relativeHlawka330Band3Box0630_4)))
        (.leaf leaf_relativeHlawka330Band3Box0630_5))
      (.leaf leaf_relativeHlawka330Band3Box0630_6))
    (.split 1 false
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0630_7)
          (.leaf leaf_relativeHlawka330Band3Box0630_8))
        (.leaf leaf_relativeHlawka330Band3Box0630_9))
      (.leaf leaf_relativeHlawka330Band3Box0630_10))

private theorem support_relativeHlawka330Band3Box0630 : ∀ j, ((model_relativeHlawka330Band3Box0630.support j).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0630_0_valid : leaf_relativeHlawka330Band3Box0630_0.Valid model_relativeHlawka330Band3Box0630 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0630_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_1_valid : leaf_relativeHlawka330Band3Box0630_1.Valid model_relativeHlawka330Band3Box0630 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0630_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_2_valid : leaf_relativeHlawka330Band3Box0630_2.Valid model_relativeHlawka330Band3Box0630 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0630_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_3_valid : leaf_relativeHlawka330Band3Box0630_3.Valid model_relativeHlawka330Band3Box0630 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0630_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_4_valid : leaf_relativeHlawka330Band3Box0630_4.Valid model_relativeHlawka330Band3Box0630 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0630_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_5_valid : leaf_relativeHlawka330Band3Box0630_5.Valid model_relativeHlawka330Band3Box0630 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0630_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_6_valid : leaf_relativeHlawka330Band3Box0630_6.Valid model_relativeHlawka330Band3Box0630 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0630_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_7_valid : leaf_relativeHlawka330Band3Box0630_7.Valid model_relativeHlawka330Band3Box0630 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0630_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_8_valid : leaf_relativeHlawka330Band3Box0630_8.Valid model_relativeHlawka330Band3Box0630 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0630_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_9_valid : leaf_relativeHlawka330Band3Box0630_9.Valid model_relativeHlawka330Band3Box0630 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0630_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0630_10_valid : leaf_relativeHlawka330Band3Box0630_10.Valid model_relativeHlawka330Band3Box0630 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0630) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0630_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0630 : tree_relativeHlawka330Band3Box0630.Valid model_relativeHlawka330Band3Box0630 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0630_0_valid,leaf_relativeHlawka330Band3Box0630_1_valid⟩,leaf_relativeHlawka330Band3Box0630_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0630_3_valid,leaf_relativeHlawka330Band3Box0630_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0630_5_valid⟩,leaf_relativeHlawka330Band3Box0630_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0630_7_valid,leaf_relativeHlawka330Band3Box0630_8_valid⟩,leaf_relativeHlawka330Band3Box0630_9_valid⟩,leaf_relativeHlawka330Band3Box0630_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0630 (p : ℝ) (hpa : (557/160 : ℝ)≤p) (hpb : p≤(223/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0630.orders model_relativeHlawka330Band3Box0630.signs := by
    simpa only [model_relativeHlawka330Band3Box0630,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0630.orders model_relativeHlawka330Band3Box0630.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0630.orders model_relativeHlawka330Band3Box0630.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0630.caps j).Valid (557/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0630_0_valid
    · exact cap_relativeHlawka330Band3Box0630_1_valid
    · exact cap_relativeHlawka330Band3Box0630_2_valid
    · exact cap_relativeHlawka330Band3Box0630_3_valid
    · exact cap_relativeHlawka330Band3Box0630_4_valid
    · exact cap_relativeHlawka330Band3Box0630_5_valid
    · exact cap_relativeHlawka330Band3Box0630_6_valid
    · exact cap_relativeHlawka330Band3Box0630_7_valid
  have hExtra : model_relativeHlawka330Band3Box0630.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0630.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0630,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0630.signs i (model_relativeHlawka330Band3Box0630.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0630 p (557/160 : ℝ) (223/64:ℚ) (223/159:ℚ) supportGridRelative223d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative223d64n64,support_relativeHlawka330Band3Box0630,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0630 valid_relativeHlawka330Band3Box0630
private def cap_relativeHlawka330Band3Box0631_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001719/10000000000000:ℚ),(7387/25000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0631_0_valid : cap_relativeHlawka330Band3Box0631_0.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0631_0) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0631_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998307432969/10000000000000:ℚ),(300359/100000000:ℚ),(82473/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0631_2_valid : cap_relativeHlawka330Band3Box0631_2.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0631_2) (p:=(557/160:ℚ)) (caps:=![⟨(128584111/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0631 : ChartReplay 64 103 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative223d64n64 (by decide) (223/159:ℚ) 184336210096712400920068793486466808746627548131060006427596747630524590935477646740469798225807783808277662684839295201744354716189229992480187671210459373991098024952510637166258229512775105272264384525568536285660837327076215641624331698441692096902683718687717666348766748815014629101755966686024447600996119048111871507688660536591856886383293626684157086220649905937183930070723330788249005710363757936306559825364679866482334449432974906696310698933019869108193375634873593868647366505351537687243115150649240459931449383992592687292109935171576310397764744695758754247586097122042589500498083888122703285965217621904536893314577991689930258719003734945469027855444792353737616288704196255263689839117317965398863937833624003731946547147574728706112202916634846016206813688055394465470385698913948867489524970213177368760309915354644248466413847530836493984323475842921289899152699213892182020527481752479817785082132049149242430799600128934734660640582504415916195353731258568460395876008125022507171199968707055275354683585006253816954750438697380580009204682090263400687934067543323355556698737274541866183728528111116896020688600470846131767357179681132218813207543056109587892271984498664348486637244116917892124092640342454171565683628208509929426962042351153033747829965582900371578527494062577431357173193580681123961668457416501241441687713840955516853352955715401768997643437114176972413062306997983200659255540362468821092586190090152359741001273414522596748362503630272782491587409413191449186341407344251526048297199685865930555658078051777241367590854385878554451690955696642797150695467107345701930563512510101386410547113698653406556363924787955514244383134962790695107144443861429329817029774536312335078323103239010858242358855949677861886427570418280024873781185365320315751877394361008916265530502575002116896171827149920902123121690091187529601196294751153235373813920904929580904035376727991785868183792832937654704946669249748910581105889045289810087601937185405048590027301408786580522890733676830806817118902104778068424211275837150074019528146502546287475635621750782974320900070355578324065428801932435952272093170168410033751128045165543815210881968636567147328836788383471060188282241615905036412846358151128275435896628135710310447153836332441611081772674072180306338901126492840032233037000686709126715723409420489894996578411953257709551953790932820495277520835173752839451179245445086895648008020912772840046253716176435858367902211159553829199188650119066783385659795810950478823024397038261675023346773638786209509660821491301326357829123992333671803698117412180206892329779987176031828568744751882007005844492593449756861878 j.val
  caps := ![cap_relativeHlawka330Band3Box0631_0,cap_relativeHlawka330Band3Box0630_0,cap_relativeHlawka330Band3Box0631_2,cap_relativeHlawka330Band3Box0630_3,cap_relativeHlawka330Band3Box0630_4,cap_relativeHlawka330Band3Box0630_7,cap_relativeHlawka330Band3Box0630_1,cap_relativeHlawka330Band3Box0630_2,cap_relativeHlawka330Band3Box0630_5,cap_relativeHlawka330Band3Box0630_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0631_0 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987285770895024261882067823233882368714631772217956459354144611732447454200689919376203178405242978919204123647184218629792760088820078274829899842686879915040783689347965744053771944359272436283793735618936917755439933558021411046747871720312961 (-2941677793226951522848559/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_1 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987244694884240438968162607412177844608141286682730531622685144906895190262726054676431781423213785492636528783738830241802041294106895116979230749501766340873158357829048833502859627429235533415435042773253360185280141905916733906948692769136898 (-1470823750744610139445599/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_2 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987537801003042018752402190290734945133854883982395368968762463232815648217679180657683202073399052767407838503547525555089173947025827123636813609661815605461354148545923525154316988908047208027941556531402517081570927788091583027577899934179586 (-1470931860548443370092309/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_3 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3988789277914981616954096044186014901526818789710450199566988565699427677222899510933633650180324853681383391284480604692410577251738938968771827532698778509843297681353490802771439983102330918654253513066431282539544197084217426176554067127853314 (-1471393482806606558907309/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_4 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3985895411744974416656745682840821439052875683384053731858015935044605195698759086395877671358481573278712744171617988477085534213143684441849553665739451623473670084227511760495678827272017817919462557175491729377001885920224728084658225000374529 (-1470326012254826205376227/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_5 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3988100805424786652744565983287487133475309843005772624702254337205435242197487875324117633100720141029422405331144953924210169473722377925877787622330266493550159196788536477986126361761251209939475108297226081159067085621841073666764708664205569 (-2942279092345624562809907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_6 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3985571908857254408685928698805726881959466088616057845139656238370371152388548222516463689831966965047586597098605501728554045616050012317333451742241072545488954236471422046543220774349229173084764372096429462780638913001572376284827065062416641 (-117616532116015926823287/25622000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_7 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3988251434828948480442929140776012617245589103676975865933053818242333263962936915010959073744390838746926795153224023121543115805552508600199967534190046868397510268985770816507268940257790182679742601092646479138763653369396718883169163100848256 (-2942390199222172578244629/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_8 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987719973241103154675000791485093120824054009468053351060795256162568203936122141657638132283369651807889634669397192480366896091627906620647623452982271765744205605776221232214028078826549420403356407502003898781890688238071681223018445450567808 (-1470999043855760594017407/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_9 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987266053367970822816251624285604156610788827789922711142987452920676348820284428377106229790846159959401668926211301099663913005958608241076388624239864765434381296421166144988796376795654892694552633847944942819081636096393864254844770721358083 (-2941663217952444561420093/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_10 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3988025790262417344552714422680106683979980320955187960224344361323046681464363238732936235307558006427071898074200933208915483995184005185905980955430930151823192966359979541128542587170787838875623522151237523505092860310516736174980323700269313 (-2942223736159143034145093/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_11 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3988033968998870306530538179791716679522536256640302861322120549592173823521133570815714612483245793240412526774793212523606184844196138240579721011950144280234765300735841160587445714214933799722115072938245966202388295094053666455670477961978115 (-1471114877731726492815621/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_12 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987733778114733162427655409296650119234413557919462383066064299508769976592061044115110897613328004898523942055509463170564418426309977200783357847380779236785675733355871089707334065262365640037151340139238993786867173699888046823092527967211650 (-2942008324875734303892361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_13 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3983570540790929997818423617706692654568303995045623214182764612540373451109181323064186033300704160142626101772007683943130512082120268163731258632245329035452608858637855887043121637881912336413791648143784249939674334387414256889145045451251842 (-367367096476231172375163/80068750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_14 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987953197464665023900750479449800648479033545512981754432900670683301059363444858020789227338115215463107496164632913224990801987062325628023045561279372352530819939341150551044793858293264090808840847845065265742794437108161432303062367483543682 (-2942170187805617587139907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_15 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3986853053224034746032728926201581993454929586590362717121181691838586826024007631044822364575442847272223148447135923387323087176078489057861774477107770017393668919516416930150382471129389992062476987576408054154394513211150824507783075247239298 (-2941358547802570567666521/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0631_16 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3987353779432853827540296659195363590221430590334126693869157153312193786648951428538211898810097756348047724582615949455916799473158759998974909399293257182721356814839182217714161549393112713285053745932247530504054562765934289265703812041433353 (-2941727995488147265734907/640550000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0631 : ChartTree 103 10 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0631_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0631_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0631_2)
                    (.leaf leaf_relativeHlawka330Band3Box0631_3))))
              (.leaf leaf_relativeHlawka330Band3Box0631_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0631_5)
              (.leaf leaf_relativeHlawka330Band3Box0631_6)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0631_7)
              (.leaf leaf_relativeHlawka330Band3Box0631_8))
            (.leaf leaf_relativeHlawka330Band3Box0631_9)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0631_10)
          (.leaf leaf_relativeHlawka330Band3Box0631_11)))
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0631_12)
            (.leaf leaf_relativeHlawka330Band3Box0631_13))
          (.leaf leaf_relativeHlawka330Band3Box0631_14))
        (.leaf leaf_relativeHlawka330Band3Box0631_15)))
    (.leaf leaf_relativeHlawka330Band3Box0631_16)

private def supportIndex_relativeHlawka330Band3Box0631 {n : ℕ} (start : ℕ) (h : start+n≤103)
    (j : Fin n) : Fin 103 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0631_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0631.support (supportIndex_relativeHlawka330Band3Box0631 0 (by decide) j)).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0631_through103 : ∀ j : Fin 39, ((model_relativeHlawka330Band3Box0631.support (supportIndex_relativeHlawka330Band3Box0631 64 (by decide) j)).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0631 : ∀ j, ((model_relativeHlawka330Band3Box0631.support j).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0631 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0631_through64 a
    rwa [hEq] at hValid
  by_cases ht103 : j.val<103
  · let a : Fin 39 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0631 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0631_through103 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0631_0_valid : leaf_relativeHlawka330Band3Box0631_0.Valid model_relativeHlawka330Band3Box0631 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0631_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_1_valid : leaf_relativeHlawka330Band3Box0631_1.Valid model_relativeHlawka330Band3Box0631 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0631_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_2_valid : leaf_relativeHlawka330Band3Box0631_2.Valid model_relativeHlawka330Band3Box0631 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0631_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_3_valid : leaf_relativeHlawka330Band3Box0631_3.Valid model_relativeHlawka330Band3Box0631 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0631_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_4_valid : leaf_relativeHlawka330Band3Box0631_4.Valid model_relativeHlawka330Band3Box0631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0631_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_5_valid : leaf_relativeHlawka330Band3Box0631_5.Valid model_relativeHlawka330Band3Box0631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0631_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_6_valid : leaf_relativeHlawka330Band3Box0631_6.Valid model_relativeHlawka330Band3Box0631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0631_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_7_valid : leaf_relativeHlawka330Band3Box0631_7.Valid model_relativeHlawka330Band3Box0631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0631_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_8_valid : leaf_relativeHlawka330Band3Box0631_8.Valid model_relativeHlawka330Band3Box0631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0631_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_9_valid : leaf_relativeHlawka330Band3Box0631_9.Valid model_relativeHlawka330Band3Box0631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0631_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_10_valid : leaf_relativeHlawka330Band3Box0631_10.Valid model_relativeHlawka330Band3Box0631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0631_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_11_valid : leaf_relativeHlawka330Band3Box0631_11.Valid model_relativeHlawka330Band3Box0631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0631_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_12_valid : leaf_relativeHlawka330Band3Box0631_12.Valid model_relativeHlawka330Band3Box0631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0631_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_13_valid : leaf_relativeHlawka330Band3Box0631_13.Valid model_relativeHlawka330Band3Box0631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0631_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_14_valid : leaf_relativeHlawka330Band3Box0631_14.Valid model_relativeHlawka330Band3Box0631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0631_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_15_valid : leaf_relativeHlawka330Band3Box0631_15.Valid model_relativeHlawka330Band3Box0631 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0631_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0631_16_valid : leaf_relativeHlawka330Band3Box0631_16.Valid model_relativeHlawka330Band3Box0631 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0631) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0631_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0631 : tree_relativeHlawka330Band3Box0631.Valid model_relativeHlawka330Band3Box0631 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0631_0_valid,⟨leaf_relativeHlawka330Band3Box0631_1_valid,⟨leaf_relativeHlawka330Band3Box0631_2_valid,leaf_relativeHlawka330Band3Box0631_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0631_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0631_5_valid,leaf_relativeHlawka330Band3Box0631_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0631_7_valid,leaf_relativeHlawka330Band3Box0631_8_valid⟩,leaf_relativeHlawka330Band3Box0631_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0631_10_valid,leaf_relativeHlawka330Band3Box0631_11_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0631_12_valid,leaf_relativeHlawka330Band3Box0631_13_valid⟩,leaf_relativeHlawka330Band3Box0631_14_valid⟩,leaf_relativeHlawka330Band3Box0631_15_valid⟩⟩,leaf_relativeHlawka330Band3Box0631_16_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0631 (p : ℝ) (hpa : (557/160 : ℝ)≤p) (hpb : p≤(223/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0631.orders model_relativeHlawka330Band3Box0631.signs := by
    simpa only [model_relativeHlawka330Band3Box0631,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0631.orders model_relativeHlawka330Band3Box0631.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0631.orders model_relativeHlawka330Band3Box0631.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0631.caps j).Valid (557/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0631_0_valid
    · exact cap_relativeHlawka330Band3Box0630_0_valid
    · exact cap_relativeHlawka330Band3Box0631_2_valid
    · exact cap_relativeHlawka330Band3Box0630_3_valid
    · exact cap_relativeHlawka330Band3Box0630_4_valid
    · exact cap_relativeHlawka330Band3Box0630_7_valid
    · exact cap_relativeHlawka330Band3Box0630_1_valid
    · exact cap_relativeHlawka330Band3Box0630_2_valid
    · exact cap_relativeHlawka330Band3Box0630_5_valid
    · exact cap_relativeHlawka330Band3Box0630_6_valid
  have hExtra : model_relativeHlawka330Band3Box0631.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0631.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0631,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0631.signs i (model_relativeHlawka330Band3Box0631.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0631 p (557/160 : ℝ) (223/64:ℚ) (223/159:ℚ) supportGridRelative223d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative223d64n64,support_relativeHlawka330Band3Box0631,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0631 valid_relativeHlawka330Band3Box0631
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (557/160 : ℝ)≤p) (hb : p≤(223/64 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0630 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0631 p ha hb X h he ht

#print axioms solution
