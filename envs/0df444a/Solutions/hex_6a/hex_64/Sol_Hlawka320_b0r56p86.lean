-- Prove2me | solution 1 for Hlawka320.b0r56p86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:24:02.922151+00:00
-- url     : https://prove2.me/submissions/5ded3579-80f3-4e03-9d3a-9f9b2ed23c94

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
private def cap_relativeHlawka320Band0BoxCap560860_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_0_valid : cap_relativeHlawka320Band0BoxCap560860_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_1_valid : cap_relativeHlawka320Band0BoxCap560860_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_2_valid : cap_relativeHlawka320Band0BoxCap560860_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_2) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_3_valid : cap_relativeHlawka320Band0BoxCap560860_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_4_valid : cap_relativeHlawka320Band0BoxCap560860_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_4) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_5_valid : cap_relativeHlawka320Band0BoxCap560860_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_6_valid : cap_relativeHlawka320Band0BoxCap560860_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560860_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486139936457/2500000000000:ℚ),(252081/10000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560860_7_valid : cap_relativeHlawka320Band0BoxCap560860_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560860_7) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560860 : ChartReplay 64 86 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 707100609591250768451763126964925402618736183320058219599174794708604594309729167253845395116315166417136250152853687513249854247734456454386752352106666225650868329260002278249040616756331918679768740182346812064945873736153857011300109887636545710714774934119883171406998089026530057935286271935005634282350518061105842334556695515142099816745473168567823174626271933424997308153046330135943031550973741781348729825348000605516527667566981690805222212784628121209895287096768824201073356543814586671018978664042672682057596151644492714114998158760409693229610560403447914541248593476181447704686661669547589888773694255037778955501597567252298150756863506508125546245580312310537715486664244956132769136824413592156785203629442902595673327988177408694400430015471244974932473609304143558381380900593447920836263915291134435458136660340042672366823064791988174919090502706619958604050650577104509809099091713590748114242554566410517354762677624736177224446507800889783928492073691520799028953085651518804593498885187551719282495306518390857661276148144439968421217972600770664003701794573212428390281529495993606557808122109421516720248904908737566954185655870488749872609639149534392488558243377996248560482086653973687269000771435537278020216263691876901005101400605058456390762392467767376063610876246319862899497397924647892010235272084381227864111561211879341046912736832973563412329361086341845567157258356983953407702674236664183018689999441324900984277542442417597783052490586513031993417751043255324521289480431990118502568902698155461369745952200705887661920282044390077620608381534698821845385239428682889570648146288634653341857071924192005951713366653282653134448522537748259799906401381269090752825961749663758095948668573380109078603090338349728313416848491435604143327917180306864923617177718897704127208140871073185746079913095039715284503302298841754413208605949998317091099556404687806624198576644216565994551137825335600726232380957575161776049831830638424199690122083138601800786769462689535155859851656195164193387985486442692053228130769008612944872535338460429662963354383599362381446658223006139230929486040548924506030034305942730017092567765187270852770958054844432433571036712604855995396637330851 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560860_0,cap_relativeHlawka320Band0BoxCap560860_1,cap_relativeHlawka320Band0BoxCap560860_2,cap_relativeHlawka320Band0BoxCap560860_3,cap_relativeHlawka320Band0BoxCap560860_4,cap_relativeHlawka320Band0BoxCap560860_5,cap_relativeHlawka320Band0BoxCap560860_6,cap_relativeHlawka320Band0BoxCap560860_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560860_0 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3498843763758788166908882593715339299674832391267059464375104519979609481201813284097792808641601230048047271759431927903065618730334561749571958203263678352174285161453323361018012839631556500345083641092415400488776321313933004358999931084099713 (-86641848348650608907997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_1 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3496835753724962039173719933671868179224920452712282085259301398958243804808699239572908253914423656985937132041138326994200343728337666040393869505999278257830529429756893658073720772486340036984729259839228918533978226686246931076627057733406849 (-43296061461542220843843/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_2 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3483349642440599811208659242897948138987454410695531720932369713464591057240358816070939359379940451887270618287461058270351629634702393618016468987245104240031136030488350857604281197306520919297089144810055903506977302227730280103489410107359361 (-862581683604768837/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_3 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3498538806286209367088025800978027054281080675367820003443713446786295067763999246986508668394620759969814370656411815408730751328416607133084770516741038295973385323044444984300783571392423776745148193576157267034332816464975276847463532297150593 (-8663429861286429889749/2150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_4 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3482870639372550378547045832015802536628433472491728981696465239297729697372105275467127609499078313812036720956961445147728278345669375174107556065066300157267603974152972289984536082785120359810416130440021592406152107340506950207746967618297985 (-10780788311362879190871/2687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_5 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3498786720979069292415769712540076233185862259633998160233380146508731496451816421615467617918361665233536103594378593465704511449968994061668975824740917467151780444654290702545703587979491826502976694602739433838269461322347071579681651447615746 (-346561746775111227/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_6 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3489973663606380946550996170486841732020481794104157755985690027271084681498561088736995914868237485247756289481980665367052506297068317577127602395319552691515931082053983260756869745455278692219296960481610945444279794270184256244790763711848579 (-86422197580510211207997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_7 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3498547610149015824871830063180587124903308991917678937573013857260115128375603204394425840462162541171937982872541427665624857781132549972360335941614041568585738840099985535159902591579851143827434928113756429964967689774504319793576172101882114 (-86634514171026743695683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_8 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3498333113669114300534970303693700377068493105585675790288677577998931177565791226090423324343414919784212331936127735425028397816414846931949037787130603623285998163696209099205353061443649273640765588565648250216734166381440611491785481633661058 (-346516813834993719/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_9 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3493085151888054863884136656783237427823353952514205989431033068054956561105230767706175880295715269527769391242704104726515864244401171493051509505409330486163257399333461893849234888978772031321363838261300303816646190418504758231300744628457735 (-86499247222735061292003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_10 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3496939186089465651935449725984032800288345746292452070396431299622914106191679476088116957444760310974651637628959187603429072936238165610106744945790807859147757592434438740700742645535493831046275861874591615248951794434906084888488548727312644 (-86594685095293414457997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_11 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3497427566052811461340747439720408761607376596244661538268646600340007506672650141805826240211098945134983114970539539100713794207926830221652142789360387213473046793456177248669211878582028352701439584450931967957785311277838149930622704422277378 (-86606778550080352542003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_12 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3497427513958948695196696913224672449207008839096758307088408637137443161605458516539361540840050340885089581073987539127446996131088880413248002108713334113692972714409812429004031342293684417304438815247699627495677720699242988141882513395339522 (-86606777239369750842003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_13 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3491607275048574035047180111485829068421192491942593861694574590765003814327489084360196548275033684662283529326848086582561285881225355859439839078734966263039876652654375381627238315935117501596957078023691625352040733936019474662581699546226819 (-540391572977663674977/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_14 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3499294818469468861219840845118521217030348622252215720410320508111956636653325220841269422249858605723855327632680683045347104017135184889241128024784242925582154981926724440996699103448879179536878414932497493709272973369978126577709522901266562 (-86653017106214774778519/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560860_15 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3496904100872898993229762134862359554192955263012239927170539094492954642871717752854487684656002606606663982996238667814090406022029256445604794353847424265363500304529937622975169402170190520218891940515798033846557072130420346627132192367890692 (-1731876341680414521/430000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560860 : ChartTree 86 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560860_0)
          (.leaf leaf_relativeHlawka320Band0BoxCap560860_1))
        (.leaf leaf_relativeHlawka320Band0BoxCap560860_2))
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560860_3)
        (.leaf leaf_relativeHlawka320Band0BoxCap560860_4)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560860_5)
              (.leaf leaf_relativeHlawka320Band0BoxCap560860_6))
            (.leaf leaf_relativeHlawka320Band0BoxCap560860_7))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560860_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560860_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560860_10))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560860_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560860_12))
            (.leaf leaf_relativeHlawka320Band0BoxCap560860_13))
          (.leaf leaf_relativeHlawka320Band0BoxCap560860_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap560860_15)))

private def supportIndex_relativeHlawka320Band0BoxCap560860 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560860_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560860.support (supportIndex_relativeHlawka320Band0BoxCap560860 0 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560860_through86 : ∀ j : Fin 22, ((model_relativeHlawka320Band0BoxCap560860.support (supportIndex_relativeHlawka320Band0BoxCap560860 64 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560860 : ∀ j, ((model_relativeHlawka320Band0BoxCap560860.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560860 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560860_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560860 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560860_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560860_0_valid : leaf_relativeHlawka320Band0BoxCap560860_0.Valid model_relativeHlawka320Band0BoxCap560860 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560860_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_1_valid : leaf_relativeHlawka320Band0BoxCap560860_1.Valid model_relativeHlawka320Band0BoxCap560860 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560860_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_2_valid : leaf_relativeHlawka320Band0BoxCap560860_2.Valid model_relativeHlawka320Band0BoxCap560860 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560860_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_3_valid : leaf_relativeHlawka320Band0BoxCap560860_3.Valid model_relativeHlawka320Band0BoxCap560860 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560860_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_4_valid : leaf_relativeHlawka320Band0BoxCap560860_4.Valid model_relativeHlawka320Band0BoxCap560860 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560860_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_5_valid : leaf_relativeHlawka320Band0BoxCap560860_5.Valid model_relativeHlawka320Band0BoxCap560860 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560860_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_6_valid : leaf_relativeHlawka320Band0BoxCap560860_6.Valid model_relativeHlawka320Band0BoxCap560860 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560860_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_7_valid : leaf_relativeHlawka320Band0BoxCap560860_7.Valid model_relativeHlawka320Band0BoxCap560860 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560860_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_8_valid : leaf_relativeHlawka320Band0BoxCap560860_8.Valid model_relativeHlawka320Band0BoxCap560860 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560860_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_9_valid : leaf_relativeHlawka320Band0BoxCap560860_9.Valid model_relativeHlawka320Band0BoxCap560860 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560860_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_10_valid : leaf_relativeHlawka320Band0BoxCap560860_10.Valid model_relativeHlawka320Band0BoxCap560860 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560860_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_11_valid : leaf_relativeHlawka320Band0BoxCap560860_11.Valid model_relativeHlawka320Band0BoxCap560860 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560860_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_12_valid : leaf_relativeHlawka320Band0BoxCap560860_12.Valid model_relativeHlawka320Band0BoxCap560860 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560860_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_13_valid : leaf_relativeHlawka320Band0BoxCap560860_13.Valid model_relativeHlawka320Band0BoxCap560860 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560860_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_14_valid : leaf_relativeHlawka320Band0BoxCap560860_14.Valid model_relativeHlawka320Band0BoxCap560860 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560860_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560860_15_valid : leaf_relativeHlawka320Band0BoxCap560860_15.Valid model_relativeHlawka320Band0BoxCap560860 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560860_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560860 : tree_relativeHlawka320Band0BoxCap560860.Valid model_relativeHlawka320Band0BoxCap560860 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560860_0_valid,leaf_relativeHlawka320Band0BoxCap560860_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560860_2_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560860_3_valid,leaf_relativeHlawka320Band0BoxCap560860_4_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560860_5_valid,leaf_relativeHlawka320Band0BoxCap560860_6_valid⟩,leaf_relativeHlawka320Band0BoxCap560860_7_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560860_8_valid,leaf_relativeHlawka320Band0BoxCap560860_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560860_10_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560860_11_valid,leaf_relativeHlawka320Band0BoxCap560860_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560860_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560860_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560860_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560860 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560860.orders model_relativeHlawka320Band0BoxCap560860.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560860,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560860.orders model_relativeHlawka320Band0BoxCap560860.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560860.orders model_relativeHlawka320Band0BoxCap560860.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560860.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560860_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560860.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560860.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560860,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560860.signs i (model_relativeHlawka320Band0BoxCap560860.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560860 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0BoxCap560860,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560860 valid_relativeHlawka320Band0BoxCap560860
private def cap_relativeHlawka320Band0BoxCap560861_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32453/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_1_valid : cap_relativeHlawka320Band0BoxCap560861_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(32453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_2_valid : cap_relativeHlawka320Band0BoxCap560861_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(499850986603/500000000000:ℚ),(541749/100000000:ℚ),(649/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_3_valid : cap_relativeHlawka320Band0BoxCap560861_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_3) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994040039013/10000000000000:ℚ),(5417/1000000:ℚ),(5417/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_4_valid : cap_relativeHlawka320Band0BoxCap560861_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_4) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997019732763/10000000000000:ℚ),(3033/1000000:ℚ),(541749/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_5_valid : cap_relativeHlawka320Band0BoxCap560861_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997019732763/10000000000000:ℚ),(541749/100000000:ℚ),(3033/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_6_valid : cap_relativeHlawka320Band0BoxCap560861_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_6) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_14 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244458013541/1250000000000:ℚ),(1632461/100000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_14_valid : cap_relativeHlawka320Band0BoxCap560861_14.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_14) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_15 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2480605505207/2500000000000:ℚ),(3409159/100000000:ℚ),(251513/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_15_valid : cap_relativeHlawka320Band0BoxCap560861_15.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_15) (p:=(129/40:ℚ)) (caps:=![⟨(45230261893/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560861_16 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560861_16_valid : cap_relativeHlawka320Band0BoxCap560861_16.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560861_16) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560861 : ChartReplay 64 132 17 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 485287580562621356609751469315973724440525759726031218551632097464265695534176190176150596200582689654343772519587249926463124591480654914744789170882904001012401590498311194066981281337299883449796698464696206404339017117413985712065878803521478471023429933880721076233292219859880436382916220785352419924344769661879393436103113475550286668123900776925996633145660160744959865419716697469963598895505741794830759780426009227825115001138460696841700274204917243121575095305757750889065144133471814819578137917720565871765824887386364004329139282512046930867525971340421266659473804239114033614854395857513492071753545358275306348554115373907504806509035009409775262950317452332965144031371663464307838260507109033773583509241839590275262475208703131866824212454752037197124928414183416797032047423756380065294836127686138983892962456889491402226520017555720725713946321828519060875647215098762324282683853866087720416834919194246182414661737937460995222411581682937943674532511819182319775414754586525661767214378260948526207618540876268057670263987547413498930834019255838263350308612812543889767989553332468832526850251341002980596595041880917456311013008919543360696314217848387430051233789796864000326697108161259575696843534135927521080381892018306930231574784384420301186781086106934112802473094933660939638319389067200581104223036464413696069553585250704189199459368374715040963338829098040565111768885580554940058543843288285081660031054841251257583405457704998171303679205674245542394813781896988876900441680134332139120565595371717520591584383467228362972776298914627745901168006522324812340370434335041850565917284923982037027996995029462057917520534880754668674270308656678430877470607264734022399482758102382225364907711150201318699447623236353691963117021547113968920880817807373334377851664290010636770425925576648798046584874708891490424841857126118969037847992395246426184161684395665542964227109682007423609017380593808411910204902597262780646720638206126941507148868174178068551529587900219819263498952897492997956974684489680772791883244362755485243747135601812160641644495614487785260469823241610269204194456390301536301518214845527867822020201763214460109444806376880941531390614559132971233412725955906126413725715562978363446590027856260305979170752245771972276274157949573506088887618173940402644108157730118194980745526512567109555731709541432301833061667496023955607400803270697631233820532764306400728536051099035988732180529297014766349688157394190497379763684586795043894493775540137241048513904378302498296601650924768510055804297946535986000678768650775641022805702118574857219343489012375415418013402925846481232629349803177151810200616418181840338217071135511559956382549562877935206592772376523045950914848236229605569740160698565958722545264150223543359396814185138062575775945036701125309619352746410736094595108162058016254172014152972842297078909025137496277948240536386983948311701422363239138888673029149015336341379564219666887454856466850764017429158259498063400022075297862667780996713884697236796178432667972524638794988663384110553328650373353132516439830750266032911058633855512892537177709584702707292139854171268499132781474532697517788686775862490920883418365585405685742902789559208489115327920338267470512809786733622344385216985962378510946297591208634204980444499666180503997093798874383090745465343303533213339186601285715285101758789588313864528924683168690010 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560860_1,cap_relativeHlawka320Band0BoxCap560861_1,cap_relativeHlawka320Band0BoxCap560861_2,cap_relativeHlawka320Band0BoxCap560861_3,cap_relativeHlawka320Band0BoxCap560861_4,cap_relativeHlawka320Band0BoxCap560861_5,cap_relativeHlawka320Band0BoxCap560861_6,cap_relativeHlawka320Band0BoxCap560860_2,cap_relativeHlawka320Band0BoxCap560860_6,cap_relativeHlawka320Band0BoxCap560860_3,cap_relativeHlawka320Band0BoxCap560860_5,cap_relativeHlawka320Band0BoxCap560860_0,cap_relativeHlawka320Band0BoxCap560860_7,cap_relativeHlawka320Band0BoxCap560860_4,cap_relativeHlawka320Band0BoxCap560861_14,cap_relativeHlawka320Band0BoxCap560861_15,cap_relativeHlawka320Band0BoxCap560861_16]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560861_0 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499179170094148704062009902520560273053367205291706996768883747361296493279495247006191325509281918825796919127107508903089102438294485419694170804635934030294018228893492640913916205721412682722213412213355615496542788044147536820036753509634304 (-86650156051838515157997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_1 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498866424589087388718497106656704908098127460796511387679412113338536840337589621732821275800373037516908813654812737428696046862451004475453232144357476124299458234613728093541270201251654429599863687354790376647720469657976801919447799724036354 (-86642410296042401874177/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_2 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499229128108532412218314889333861108238928648718157907623653815723664875712479252872349382695023241192974081049487608243257851026347125594733614554281805276132070424605155051449340887704918798728464824397957150549542588456976373857549641254752514 (-86651391097804743263039/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_3 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497280869735287814466311398522911897981697300309663023574638468220755338040312641959460293729206523400724171064058681269662560812569326303174824707869036753539802487427039887005357250332243467840961336189304307741508317142003069680558247401779330 (-21650786458480433359073/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_4 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498703527080247163537886561206281781473626832225220996334362786415266431688818917924709142403765211305192314039671110985722018532837493120994074253328079343711905510458593255005822421983402625208960048535168823703210760807638119971795476677972224 (-86638374713686128145683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_5 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498362624842365798154232619687947248040428047289949710152543410556314496993991357613829825462730578198108987949566017298961052762700234899887389721982018268299297789044982483001430742335003913118682111982873221594039308621976496055833904133771393 (-346519735177830993/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_6 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499288957909908730176247434289870399725729403045934073579511791538510319347001840945397114510858656522230499943040615104594349423392270490715828069575008980690010941291821044282311308478055654206889953514458547073880828249593167205017682114302214 (-86652872140593102905711/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_7 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498720822242682310904674272470311146409528164101593347228702185637429394818907764292444475466487395367560341949795826264941092534177301251157999998194844189602516301399574383345586921038948807615956715195263934165290797352962330636001315867275392 (-86638803273673145911677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_8 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498701130762560100363812597114721969849779616204932569216915713949276788804717028472216967938567400391598354426105173769060091717560918735343595606933400215276920039240610610759959222619495819209489754196853671632786685480331214635861997180649600 (-86638316599960740895683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_9 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497878646810422849099465712361276072259984602757755745135841527258040019421101792136224620178390113717545124227662338486339005842803489397412251159497149617315823531978695641619833670337254656089200730620813655212607372193123228208381159300976896 (-43308975570059251518843/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_10 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497017535259051817021860101076869198157693207786465745437764594366828316270574472578051938785555627452487547736868178302482855702536079127817056055008850200467521190936142651398776605086308511163978088857437277016946992909693118184620881912209536 (-86596624697713487542003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_11 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3488084088969532974517035119011817844668264085282383393124098002374097833338381498866133220366881700643371609953475078238906972432642233331998618759006809392574197363875166779977318321504119072084436759163992220541609904279230110832432450427736194 (-21593851629435799303371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_12 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498179488867843874781510288479706797367767643514282812335382299933387856062693813559360230747244977682778351395059482584050403413941721493326319469989295859827968509296346315670957034625426079944850957288427707518571585463862600537034183954190592 (-1082817486565307011921/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_13 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497878646810422849099448361619513768975535986032796115885080484230642301061473441168850961602209384554456523761469955678511725260098926725057389356450608012594004197879636047339526805726734830889374714776753228778899032281412605916188084383568128 (-86617948660678910392003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_14 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499189172115797438252913875920796130601980367994069618367043459200159248497187906830909854838675984081292710934401237311231253503076962889001991481312673051788118230343157590394411030767739792038303329499386867824379847024349917530503104721682560 (-86650402695615601405487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_15 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3484872085579669645250458224184708778515608353526672751024845388761817202166029173158859282435044249872811792853235600115090542399763363687935774840460468059172647302871542807470976742891231934662384059328867477696738774698491557913109044338757762 (-86295867388263469257997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_16 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498777005473665367475120302207285452768639427276747983094705189809469943609905102479233712864426951890284557267185614318330058305543252455195395564690440495860528696552271711169294579372063258647267941287283126363163350860625160407177536101208320 (-86640195650823011292003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_17 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498362624842365798154232619687947248040428047289949710152543410556314496993991357613829825462730578198108987949566017298961052762700234899887458151829949668891454243622440786832949548175051944248865797165905057877246808793179962034790532956360833 (-86629935213713749707997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_18 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499289192332290643036916371780908923782891203312479302397987173879908667648719200351440109448472917058363474347256147329717247709141255008715241569334955025311257274062690998256971820197845777300319303317134035874737673159925157519935828160467206 (-86652877955403423744289/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_19 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498777370130704815908925581231385082526080567695394556015389033895121617134796343108555275066110471814664697689389524094470627367793572706983641938691457841590340781022124571926251759824322818361381083274244029186055709673971295843249672072515840 (-86640204181768109207997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_20 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498432456665391413064066028979907491870934727249961178495146353828539081290086706482138083985164389059279838758746523622672824907435053159381567370161933650631932535895688911993173275730262535697620458247100672562344553791071174599624707472646273 (-86631662658208538891019/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_21 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499339515003713836886171539909330768024527614117414549824827824876036416786952691182913087572005083403365230005724383582002510875163139998306478696573134133284607381946088056633887537288166904091092486175209011211824102207096388334742041322115334 (-86654124925666374295273/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_22 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3495350635838557222428145390410015099158006116423450965622166161639760467497217564673930634752283222770672841213441863864035638447899078999611035623445688263836861450753985729046052279983002952498965432278201647868491482629953601076198324378787969 (-86555347606391921005711/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_23 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498727229787800933879417859237638151380187371621681792889810103530099552843917744846928217559349765004423161591328325537832375026626612874673604587835980623879154420962844755626114463215969958237412778981118963171864336221116454886386914585358464 (-86638963488520192507997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_24 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499050915004041243293627092424971245924724161135532352812808234101698933732212005105134442803707021817418784921461437744474914486419918524539234018105271657675738257480493896677804969953004144983322572767551282301867514400848552110042837353660544 (-86646977369580736845683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_25 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497435249897568195738528927245861807718097571307413321268555650626859838019339668544594089447515329985157633882615368674149391000910867145414948891421727708650712952336504962719741844530969487514852953168502231355800324274900189068800190137553161 (-86606969328744800504317/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_26 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498614420528001253466329204725385515146021931757015961276387994487738226891092490341629451214452812883537812220148015688551669715319145088561769125191751180360614082799133557755021021195137586326521679482679144999759520592629585126086998096138505 (-866361691953050877/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_27 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498035605618909277486854417209656035375770938600591886783627594211804016664309535225987604517427689864347224610263487987223472081689993743387097212281793034831759274084070076834199395893694400680449783388741272778688604005806431723486581680820480 (-86621836973782536942003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_28 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3497048010168764459535219160904312191133558179110222711393325399226375571646345377111787260474112279362299286291627775756856693617114503274894706492891602616674118032035386576017291019482156679470953546256511283217701660085224238251367950723313792 (-21649344958071763134129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_29 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3499042788361451042678857086403267287778441540423152521005236425633156692745168546458313344074548110282477054942872088067523746976036624677775044443844744685473974134408545818948829393884364912180222169331359324101808674505944362624904782385828096 (-10830846984037289990379/2687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_30 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498590066647162755997258849617635410416445093893658773714743639013108660834742802140609798757287448370710263986852773796471916472925864693489979694618506459873555062106965410337810291379348035405798054759038884223817995109387403842902158799589639 (-21658891576782537040871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560861_31 : ReplayLeaf 132 17 := (decodeReplayLeaf 16 3498321939535552440063921603204311635958114004691809241797253880345056713430071168890431025421686365566900160031177831654433463570660277913919021983807744338721423080432275364440878743470825650371111784549284060548617631118197805827461062663487618 (-21657231493700003328371/5375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560861 : ChartTree 132 17 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560861_0)
                (.split 0 true
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560861_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560861_2))
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_3)))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560861_4)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_5)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_6))))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560861_7)
              (.leaf leaf_relativeHlawka320Band0BoxCap560861_8)))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_9)
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_10)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560861_11))
      (.split 0 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_13))
          (.leaf leaf_relativeHlawka320Band0BoxCap560861_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap560861_15)))
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560861_16)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_17)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_18)))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560861_19)
                (.split 2 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560861_20)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560861_21))
                  (.leaf leaf_relativeHlawka320Band0BoxCap560861_22))))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560861_23)
              (.leaf leaf_relativeHlawka320Band0BoxCap560861_24)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_25)
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_26)))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_27)
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_28))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_29)
            (.leaf leaf_relativeHlawka320Band0BoxCap560861_30))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560861_31))

private def supportIndex_relativeHlawka320Band0BoxCap560861 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560861_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560861.support (supportIndex_relativeHlawka320Band0BoxCap560861 0 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560861_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560861.support (supportIndex_relativeHlawka320Band0BoxCap560861 64 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560861_through132 : ∀ j : Fin 4, ((model_relativeHlawka320Band0BoxCap560861.support (supportIndex_relativeHlawka320Band0BoxCap560861 128 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560861 : ∀ j, ((model_relativeHlawka320Band0BoxCap560861.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560861 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560861_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560861 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560861_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560861 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560861_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560861_0_valid : leaf_relativeHlawka320Band0BoxCap560861_0.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560861_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_1_valid : leaf_relativeHlawka320Band0BoxCap560861_1.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560861_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_2_valid : leaf_relativeHlawka320Band0BoxCap560861_2.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560861_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_3_valid : leaf_relativeHlawka320Band0BoxCap560861_3.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560861_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_4_valid : leaf_relativeHlawka320Band0BoxCap560861_4.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560861_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_5_valid : leaf_relativeHlawka320Band0BoxCap560861_5.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_6_valid : leaf_relativeHlawka320Band0BoxCap560861_6.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_7_valid : leaf_relativeHlawka320Band0BoxCap560861_7.Valid model_relativeHlawka320Band0BoxCap560861 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560861_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_8_valid : leaf_relativeHlawka320Band0BoxCap560861_8.Valid model_relativeHlawka320Band0BoxCap560861 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560861_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_9_valid : leaf_relativeHlawka320Band0BoxCap560861_9.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_10_valid : leaf_relativeHlawka320Band0BoxCap560861_10.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_11_valid : leaf_relativeHlawka320Band0BoxCap560861_11.Valid model_relativeHlawka320Band0BoxCap560861 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560861_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_12_valid : leaf_relativeHlawka320Band0BoxCap560861_12.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560861_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_13_valid : leaf_relativeHlawka320Band0BoxCap560861_13.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560861_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_14_valid : leaf_relativeHlawka320Band0BoxCap560861_14.Valid model_relativeHlawka320Band0BoxCap560861 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_15_valid : leaf_relativeHlawka320Band0BoxCap560861_15.Valid model_relativeHlawka320Band0BoxCap560861 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560861_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_16_valid : leaf_relativeHlawka320Band0BoxCap560861_16.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560861_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_17_valid : leaf_relativeHlawka320Band0BoxCap560861_17.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_18_valid : leaf_relativeHlawka320Band0BoxCap560861_18.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_19_valid : leaf_relativeHlawka320Band0BoxCap560861_19.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560861_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_20_valid : leaf_relativeHlawka320Band0BoxCap560861_20.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_21_valid : leaf_relativeHlawka320Band0BoxCap560861_21.Valid model_relativeHlawka320Band0BoxCap560861 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_22_valid : leaf_relativeHlawka320Band0BoxCap560861_22.Valid model_relativeHlawka320Band0BoxCap560861 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560861_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_23_valid : leaf_relativeHlawka320Band0BoxCap560861_23.Valid model_relativeHlawka320Band0BoxCap560861 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560861_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_24_valid : leaf_relativeHlawka320Band0BoxCap560861_24.Valid model_relativeHlawka320Band0BoxCap560861 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560861_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_25_valid : leaf_relativeHlawka320Band0BoxCap560861_25.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560861_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_26_valid : leaf_relativeHlawka320Band0BoxCap560861_26.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560861_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_27_valid : leaf_relativeHlawka320Band0BoxCap560861_27.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_28_valid : leaf_relativeHlawka320Band0BoxCap560861_28.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_29_valid : leaf_relativeHlawka320Band0BoxCap560861_29.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560861_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_30_valid : leaf_relativeHlawka320Band0BoxCap560861_30.Valid model_relativeHlawka320Band0BoxCap560861 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560861_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560861_31_valid : leaf_relativeHlawka320Band0BoxCap560861_31.Valid model_relativeHlawka320Band0BoxCap560861 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560861) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560861_31 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560861 : tree_relativeHlawka320Band0BoxCap560861.Valid model_relativeHlawka320Band0BoxCap560861 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560861_0_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560861_1_valid,leaf_relativeHlawka320Band0BoxCap560861_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560861_3_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_4_valid,⟨leaf_relativeHlawka320Band0BoxCap560861_5_valid,leaf_relativeHlawka320Band0BoxCap560861_6_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_7_valid,leaf_relativeHlawka320Band0BoxCap560861_8_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_9_valid,leaf_relativeHlawka320Band0BoxCap560861_10_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560861_11_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560861_12_valid,leaf_relativeHlawka320Band0BoxCap560861_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560861_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560861_15_valid⟩⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560861_16_valid,⟨leaf_relativeHlawka320Band0BoxCap560861_17_valid,leaf_relativeHlawka320Band0BoxCap560861_18_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_19_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560861_20_valid,leaf_relativeHlawka320Band0BoxCap560861_21_valid⟩,leaf_relativeHlawka320Band0BoxCap560861_22_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_23_valid,leaf_relativeHlawka320Band0BoxCap560861_24_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_25_valid,leaf_relativeHlawka320Band0BoxCap560861_26_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560861_27_valid,leaf_relativeHlawka320Band0BoxCap560861_28_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560861_29_valid,leaf_relativeHlawka320Band0BoxCap560861_30_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560861_31_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560861 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560861.orders model_relativeHlawka320Band0BoxCap560861.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560861,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560861.orders model_relativeHlawka320Band0BoxCap560861.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560861.orders model_relativeHlawka320Band0BoxCap560861.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560861.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560860_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_14_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_15_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_16_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560861.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560861.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560861,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560861.signs i (model_relativeHlawka320Band0BoxCap560861.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560861 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0BoxCap560861,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560861 valid_relativeHlawka320Band0BoxCap560861
private def model_relativeHlawka320Band0BoxCap560862 : ChartReplay 64 49 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 206424328340546523096558286053402249775747204906474487227267088639727347695635052891563280848488868883383171649120140309349072787210305853758210213396485041451112596517501027131683203208493897681583461066900243109781753678494709063612849507450154635631723643233628145065517310854203512701455627786184216997413794928859298714255980327948717774605946413462170946327392947516483381884921613460563994149632685412157832371015613460440344099074904851628474289649561442875316376714054775067841212045213540925360140650801908614329588368232529730218054952706871492002296366948048057765935409985866003798326967916888921558842199471344058331720984055089608602117920258048421826581739753141450585753278662768368351799664820528661976678334422092726996595580312778062886013903718687867938010621292216006356453314069612473866855364323483816375299902008354703469219712715728272220063599722131819344179246506517750053801931670440070131043805247799876010875589166176955332695660848140049744344408975479601896105346187708755562981135118556040223207509362016749835128169670740879846492515691115106567702149361325217909163165582902346363179272157120348662918384257598802518813972044401674848109944577573381239868007179700925011078333637508096742306352402987895560658033266349270917820839824 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560860_0,cap_relativeHlawka320Band0BoxCap560860_3,cap_relativeHlawka320Band0BoxCap560860_4,cap_relativeHlawka320Band0BoxCap560860_2,cap_relativeHlawka320Band0BoxCap560860_7,cap_relativeHlawka320Band0BoxCap560860_5,cap_relativeHlawka320Band0BoxCap560861_16]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560862_0 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3499018200058229492488603827294430618967389621430388342769684811219835299474302458805877933021743148176829019532204113721264384215069862952111169139401211218322644737034158313515987799848663290356687862852347962004680629936509112131528535575982209 (-86646167536759455492003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_1 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3481086033869156357605338215019155755000282840898247778219548790563664079148281077925376293618258840741359242048091836952926993586660963821153367860868831076723730539881371721070069020758200896595667199865778097630389137780963019657599389034049665 (-21550528378067778646629/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_2 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3497049885547824039327761917713440931325390821102544749212510250052759989386802417316421211932601925877071832416675293567277277460082748831272357182330372943670515581270526329830336900769945184809079751079779092270357407791710552452081068025237632 (-86597427134187021211677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_3 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3497731038850301497607060532713148671157149908687765924118688853072938045807170770041538033332821764820791861323666532102400078493710037757488260373388975505393227378993771879831812281298006513088235416934697600273929571765228190581417554316939524 (-21653573456074045996629/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_4 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3490808363569334823207852984496897325987413065586119573873172942132103886931021106435947436151341510856506749117332995505027462798904248439092983451921841886336793463306095242211859882761615532763726729267092284442339754010396767648488893617328386 (-86442868937879637792003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_5 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3498060324156787758846408349643972100542746169683836284062511178701766486686409967584092430404092919684251672675431832706377994525276838713023323820263294858748886005864578624549903527658532589792336953427963572815039372133473695049910076924952705 (-433112240460913323/107500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560862_6 : ReplayLeaf 49 7 := (decodeReplayLeaf 16 3498867726935656698882403059846515287209860296783165950195805756265576840452234653107877945129726825247567658817701425084168791735115521006813887647273223921649832805412667382262837121751534613826635743767297219879091766697701614371330044955250946 (-86642443337461055592003/21500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560862 : ChartTree 49 7 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560862_0)
        (.leaf leaf_relativeHlawka320Band0BoxCap560862_1))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560862_2)
          (.leaf leaf_relativeHlawka320Band0BoxCap560862_3))
        (.leaf leaf_relativeHlawka320Band0BoxCap560862_4)))
    (.split 0 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560862_5)
      (.leaf leaf_relativeHlawka320Band0BoxCap560862_6))

private theorem support_relativeHlawka320Band0BoxCap560862 : ∀ j, ((model_relativeHlawka320Band0BoxCap560862.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0BoxCap560862_0_valid : leaf_relativeHlawka320Band0BoxCap560862_0.Valid model_relativeHlawka320Band0BoxCap560862 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560862_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_1_valid : leaf_relativeHlawka320Band0BoxCap560862_1.Valid model_relativeHlawka320Band0BoxCap560862 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560862_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_2_valid : leaf_relativeHlawka320Band0BoxCap560862_2.Valid model_relativeHlawka320Band0BoxCap560862 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560862_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_3_valid : leaf_relativeHlawka320Band0BoxCap560862_3.Valid model_relativeHlawka320Band0BoxCap560862 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560862_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_4_valid : leaf_relativeHlawka320Band0BoxCap560862_4.Valid model_relativeHlawka320Band0BoxCap560862 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560862_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_5_valid : leaf_relativeHlawka320Band0BoxCap560862_5.Valid model_relativeHlawka320Band0BoxCap560862 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560862_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560862_6_valid : leaf_relativeHlawka320Band0BoxCap560862_6.Valid model_relativeHlawka320Band0BoxCap560862 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560862) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560862_6 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560862 : tree_relativeHlawka320Band0BoxCap560862.Valid model_relativeHlawka320Band0BoxCap560862 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560862_0_valid,leaf_relativeHlawka320Band0BoxCap560862_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560862_2_valid,leaf_relativeHlawka320Band0BoxCap560862_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560862_4_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560862_5_valid,leaf_relativeHlawka320Band0BoxCap560862_6_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560862 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560862.orders model_relativeHlawka320Band0BoxCap560862.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560862,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560862.orders model_relativeHlawka320Band0BoxCap560862.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560862.orders model_relativeHlawka320Band0BoxCap560862.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560862.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560860_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560860_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560861_16_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560862.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560862.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560862,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560862.signs i (model_relativeHlawka320Band0BoxCap560862.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560862 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0BoxCap560862,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560862 valid_relativeHlawka320Band0BoxCap560862
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(259/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560860 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560861 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560862 p ha hb X h he ht

#print axioms solution
