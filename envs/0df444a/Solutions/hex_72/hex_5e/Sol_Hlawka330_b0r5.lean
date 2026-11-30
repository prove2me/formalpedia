-- Prove2me | solution 1 for Hlawka330.b0r5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:36.074494+00:00
-- url     : https://prove2.me/submissions/1ba7a97c-bd85-40df-8a79-1b1ec0ec50b2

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

def gridExponentsRelative529d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224757262504, 10224757262507), (10451018902463, 10451018902466), (10678771966177, 10678771966180),
  (10908003803812, 10908003803815), (11138702057891, 11138702057894), (11370854652384, 11370854652387), (11604449782358, 11604449782361),
  (11839475904142, 11839475904145), (12075921725989, 12075921725992), (12313776199190, 12313776199193), (12553028509620, 12553028509623),
  (12793668069685, 12793668069688), (13035684510651, 13035684510654), (13279067675328, 13279067675331), (13523807611089, 13523807611092),
  (13769894563204, 13769894563207), (14017318968478, 14017318968481), (14266071449158, 14266071449161), (14516142807122, 14516142807125),
  (14767524018301, 14767524018304), (15020206227355, 15020206227358), (15274180742558, 15274180742561), (15529439030906, 15529439030909),
  (15785972713425, 15785972713428), (16043773560661, 16043773560664), (16302833488366, 16302833488369), (16563144553337, 16563144553340),
  (16824698949439, 16824698949442), (17087489003762, 17087489003765), (17351507172945, 17351507172948), (17616746039622, 17616746039625),
  (17883198309017, 17883198309020), (18150856805655, 18150856805658), (18419714470200, 18419714470203), (18689764356406, 18689764356409),
  (18960999628179, 18960999628182), (19233413556744, 19233413556747), (19506999517911, 19506999517914), (19781750989438, 19781750989441),
  (20057661548487, 20057661548490), (20334724869162, 20334724869165), (20612934720140, 20612934720143), (20892284962371, 20892284962374),
  (21172769546862, 21172769546865), (21454382512536, 21454382512539), (21737117984151, 21737117984154), (22020970170300, 22020970170303),
  (22305933361464, 22305933361467), (22592001928135, 22592001928138), (22879170318994, 22879170318997), (23167433059145, 23167433059148),
  (23456784748413, 23456784748416), (23747220059678, 23747220059681), (24038733737277, 24038733737280), (24331320595446, 24331320595449),
  (24624975516807, 24624975516810), (24919693450902, 24919693450905), (25215469412776, 25215469412779), (25512298481593, 25512298481596),
  (25810175799295, 25810175799298), (26109096569302, 26109096569305), (26409056055248, 26409056055251), (26710049579752, 26710049579755),
  (27012072523221, 27012072523224)
]

def supportGridRelative529d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative529d160n64[i.val]!⟩

theorem supportGridValidRelative529d160n64 : supportGridRelative529d160n64.Valid (529/369:ℚ) (529/369:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_0_valid : cap_relativeHlawka330Band0Box0050_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_1_valid : cap_relativeHlawka330Band0Box0050_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_2_valid : cap_relativeHlawka330Band0Box0050_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_3_valid : cap_relativeHlawka330Band0Box0050_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_4_valid : cap_relativeHlawka330Band0Box0050_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_5_valid : cap_relativeHlawka330Band0Box0050_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_6_valid : cap_relativeHlawka330Band0Box0050_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0050_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0050_7_valid : cap_relativeHlawka330Band0Box0050_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0050_7) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0050 : ChartReplay 64 99 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n64 (by decide) (529/369:ℚ) 5229692665790644885672750035599003301871431899629059087711426278936882658909664303700030433103530798355419806840565852141676226826455545869414299532577583476989215898476138147316300088056518007583661357385921920498336279612475926831959358070373343504300670357321040905460293176365848381979849158584488919318171895769217358004792593901727757737221432035065416701735920765779150600087071800040281059014738983885397379941277708440432923578022379318325625169992404889046288612858219540942068749767879341780197091910113188043766309319746569876939987862354341022989161564591552091626444542989904050254493615754580938911872952120468025739615943639473121076162490817657771192686738773421987707073273198799967224553606500218815239786774860355717879543512952767872840578702673302481357151994209167691363802792898562525790019207260687552595800093578637288926443168239146738677285868958084939430048294087911792238673043908079859581864894126780524071302372177818586815975313841880249822401060742229066663392899940382891666925649898361950431128770300513998746242049980209565424579299308445320020849791942158070660470926496855318601475356480672463893825666257013677347021819831318181292124655822746658424002406462305217017926804384494352523145722647328595417302869571105131600298691566981433659110859652058233073832821370866950676847788282672208406153568234051480197805892494717643612574320685683945068936899666482256411393617853205247798660508713667885934239458172558015558878497603159265296343275933537572537466681221253515286785893110720849468440585617688433273587468780183734752735034086061790833088944848540489065934407120425473949110489802212279123394551987884105114353276284571614521075230633212073142740849622695817609307482989607786042074118863683153725797171767002098755029977979278913555717040923679656642053302695888008148367989512857606626988891148002945386127975172389740048492288428875502351463123832023914833962072299839665145490052101226003100255894794503164659008354012711836507558746654243247544961891819597326855128778724549056520528983139070139604857946921232019720147923035480380089905339704652346478049797977554294852121354136413149490252962792778969667521037151978759299916832455008319340992653924928879279582223895830105301109770836408605574708872488299998127995276466918192609122624628731157464956448803457833258943607398225496100082755183087707383566847192147724181780373296359423865018327319207282861707945124000206629423690074764201503375745590780160010853902172203534911305162992671945079406933771715032307350302549690355115417687501715437543751614 j.val
  caps := ![cap_relativeHlawka330Band0Box0050_0,cap_relativeHlawka330Band0Box0050_1,cap_relativeHlawka330Band0Box0050_2,cap_relativeHlawka330Band0Box0050_3,cap_relativeHlawka330Band0Box0050_4,cap_relativeHlawka330Band0Box0050_5,cap_relativeHlawka330Band0Box0050_6,cap_relativeHlawka330Band0Box0050_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0050_0 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641914478668923368285704220771531648847879860439564303827276704603810596369221570094329879960516493047958406895873284850634135862463684604071076707481528106635234839238180663975180569166704375571448453253844586219989618688019463474736165990596864 (-131082423842161999/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_1 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641647888326265217573103487407949976084027921062679256392792731299292234880666881593636077540310294580589412563588790078895120132840067167998578112634858124694533638816532964670313742414293324514256031200204927728853994187495600041130934098468992 (-41943304602194163/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_2 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641810785835106433529905252980749850271185075669572453506656909326614717563658591339819231870829104534328578644804951008917520730331004088551925804617429194254957487556151647057727591114961290150157474167590393298130954098053633931292025267847424 (-419451815310593607/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_3 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641551488633233429869903916486375365685362800672336212372838840188198372553138579534636762694278554841666018165663740949284093847550592885023392376718466444097467355561031192639684703885820575731637189773117478262393313303093611395177494935142658 (-2097109737063036401/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_4 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641682478651135923363824912936720905455855634517386187646984942644112685419486678308541515774792353531743587359725729607561002084825194383480495426371928028389272266716275262559928041325483703306499527154112422160345494359960581996353934604796163 (-2097185199053079539/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_5 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641745199661895335796544421565620396119918893681551997433193521628955496988886025417990627532523006998225183153817371596303265785185211448889616665742555077075859022606692189471973606636198202082074413181131965117950400385425188632220078075707651 (-2097221269247992051/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_6 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3640314728237522794422554841747608646257419989540339135542261942302226227764682128556033086026356436401720950757570751394456606585092243878202324971095775606798797819184477345057651686162378544707667295539281265887509003341279046160669225668215040 (-2096397537012703061/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_7 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3640150085584279627835923964858370982039005530284954736298756197729697920020739988256398095370523869399540957750981453434469075438273107542490233852370374201265519490527001876531794496991459881594647708086676264489421166304287754162936593252516098 (-419260541779605367/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_8 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3640323480006466108511399716867980579156192979570543978467664409377836295703707134926947359898101812094245498510463939674138445204856832510058771033585875992874985381602722431516381465976948054899455380563986423885243032564661422091243952315465984 (-20964025583826927/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_9 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3640432694789735957637879400549554981550030791422481917519998420579733699585870846808956039961230679908366585829857312720246590961986343499685686042565435102254890233163565434336872887216064077307736782936300050072470930555094528969968065500578050 (-2096465496566736157/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_10 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3640475698273441435060832889244943430308154261027675621271106641856942254805269331568060859054090405815367447765633135659582303304276775045974217562056317745250585630900640832592145991336634746340925433061688115366230642340793251716079666254024834 (-1048245098549072847/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_11 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641524920763228046677384705692797425938542013800174327693208977863088927461611111971728449479088848430879114586172278926869049168582592613459457085724283905800879941528716644425433007375441870001833202204200280723932817378800248587538612682391814 (-1048547222776498617/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_12 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3641837197423523917658623426765074615264587989449552104750262141588526683846929414068437386225129529691665171862182961351533285224564153209113344312508697350017470279304561357127805762186374476578867628750269573091008391844841870326668452224467203 (-209727429665833939/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0050_13 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3637047713728588140511625560733073063500985027737332133007586646122393529571861081523404756692793225199936675345782638498667254398482997115110288852387093274193660203507145317147172055641518901864227365652270830454564673081303492173350711111692418 (-41890321992248373/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0050 : ChartTree 99 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0050_0)
            (.leaf leaf_relativeHlawka330Band0Box0050_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0050_2)
            (.leaf leaf_relativeHlawka330Band0Box0050_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0050_4)
            (.leaf leaf_relativeHlawka330Band0Box0050_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0050_6)
              (.leaf leaf_relativeHlawka330Band0Box0050_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0050_8)
              (.leaf leaf_relativeHlawka330Band0Box0050_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0050_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0050_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0050_12)
        (.leaf leaf_relativeHlawka330Band0Box0050_13)))

private def supportIndex_relativeHlawka330Band0Box0050 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0050_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0050.support (supportIndex_relativeHlawka330Band0Box0050 0 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0050_through99 : ∀ j : Fin 35, ((model_relativeHlawka330Band0Box0050.support (supportIndex_relativeHlawka330Band0Box0050 64 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0050 : ∀ j, ((model_relativeHlawka330Band0Box0050.support j).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0050_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0050_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0050_0_valid : leaf_relativeHlawka330Band0Box0050_0.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0050_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_1_valid : leaf_relativeHlawka330Band0Box0050_1.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0050_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_2_valid : leaf_relativeHlawka330Band0Box0050_2.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0050_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_3_valid : leaf_relativeHlawka330Band0Box0050_3.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0050_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_4_valid : leaf_relativeHlawka330Band0Box0050_4.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0050_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_5_valid : leaf_relativeHlawka330Band0Box0050_5.Valid model_relativeHlawka330Band0Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0050_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_6_valid : leaf_relativeHlawka330Band0Box0050_6.Valid model_relativeHlawka330Band0Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0050_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_7_valid : leaf_relativeHlawka330Band0Box0050_7.Valid model_relativeHlawka330Band0Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0050_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_8_valid : leaf_relativeHlawka330Band0Box0050_8.Valid model_relativeHlawka330Band0Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0050_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_9_valid : leaf_relativeHlawka330Band0Box0050_9.Valid model_relativeHlawka330Band0Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0050_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_10_valid : leaf_relativeHlawka330Band0Box0050_10.Valid model_relativeHlawka330Band0Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0050_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_11_valid : leaf_relativeHlawka330Band0Box0050_11.Valid model_relativeHlawka330Band0Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0050_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_12_valid : leaf_relativeHlawka330Band0Box0050_12.Valid model_relativeHlawka330Band0Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0050_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0050_13_valid : leaf_relativeHlawka330Band0Box0050_13.Valid model_relativeHlawka330Band0Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0050_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0050 : tree_relativeHlawka330Band0Box0050.Valid model_relativeHlawka330Band0Box0050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0050_0_valid,leaf_relativeHlawka330Band0Box0050_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0050_2_valid,leaf_relativeHlawka330Band0Box0050_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0050_4_valid,leaf_relativeHlawka330Band0Box0050_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0050_6_valid,leaf_relativeHlawka330Band0Box0050_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0050_8_valid,leaf_relativeHlawka330Band0Box0050_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0050_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0050_11_valid,⟨leaf_relativeHlawka330Band0Box0050_12_valid,leaf_relativeHlawka330Band0Box0050_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0050 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0050.orders model_relativeHlawka330Band0Box0050.signs := by
    simpa only [model_relativeHlawka330Band0Box0050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0050.orders model_relativeHlawka330Band0Box0050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0050.orders model_relativeHlawka330Band0Box0050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0050.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0050_0_valid
    · exact cap_relativeHlawka330Band0Box0050_1_valid
    · exact cap_relativeHlawka330Band0Box0050_2_valid
    · exact cap_relativeHlawka330Band0Box0050_3_valid
    · exact cap_relativeHlawka330Band0Box0050_4_valid
    · exact cap_relativeHlawka330Band0Box0050_5_valid
    · exact cap_relativeHlawka330Band0Box0050_6_valid
    · exact cap_relativeHlawka330Band0Box0050_7_valid
  have hExtra : model_relativeHlawka330Band0Box0050.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0050.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0050.signs i (model_relativeHlawka330Band0Box0050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0050 p (33/10 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n64,support_relativeHlawka330Band0Box0050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0050 valid_relativeHlawka330Band0Box0050
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(529/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0050 p ha hb X h he ht

#print axioms solution
