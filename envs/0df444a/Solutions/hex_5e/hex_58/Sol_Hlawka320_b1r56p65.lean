-- Prove2me | solution 1 for Hlawka320.b1r56p65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:55:18.293463+00:00
-- url     : https://prove2.me/submissions/58162309-f680-435d-b7d9-225b5755d394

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

def gridExponentsRelative527d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225131862264, 10225131862267), (10451778848714, 10451778848717), (10679927967309, 10679927967312),
  (10909566530319, 10909566530322), (11140682142808, 11140682142811), (11373262691722, 11373262691725), (11607296335526, 11607296335529),
  (11842771494370, 11842771494373), (12079676840738, 12079676840741), (12318001290558, 12318001290561), (12557733994742, 12557733994745),
  (12798864331127, 12798864331130), (13041381896796, 13041381896799), (13285276500756, 13285276500759), (13530538156952, 13530538156955),
  (13777157077594, 13777157077597), (14025123666789, 14025123666792), (14274428514442, 14274428514445), (14525062390439, 14525062390442),
  (14777016239065, 14777016239068), (15030281173669, 15030281173672), (15284848471551, 15284848471554), (15540709569059, 15540709569062),
  (15797856056893, 15797856056896), (16056279675589, 16056279675592), (16315972311202, 16315972311205), (16576925991138, 16576925991141),
  (16839132880172, 16839132880175), (17102585276602, 17102585276605), (17367275608564, 17367275608567), (17633196430478, 17633196430481),
  (17900340419635, 17900340419638), (18168700372906, 18168700372909), (18438269203572, 18438269203575), (18709039938276, 18709039938279),
  (18981005714073, 18981005714076), (19254159775602, 19254159775605), (19528495472339, 19528495472342), (19804006255964, 19804006255967),
  (20080685677804, 20080685677807), (20358527386379, 20358527386382), (20637525125015, 20637525125018), (20917672729552, 20917672729555),
  (21198964126121, 21198964126124), (21481393328993, 21481393328996), (21764954438506, 21764954438509), (22049641639052, 22049641639055),
  (22335449197131, 22335449197134), (22622371459469, 22622371459472), (22910402851193, 22910402851196), (23199537874065, 23199537874068),
  (23489771104769, 23489771104772), (23781097193254, 23781097193257), (24073510861122, 24073510861125), (24367006900069, 24367006900072),
  (24661580170376, 24661580170379), (24957225599433, 24957225599436), (25253938180322, 25253938180325), (25551712970429, 25551712970432),
  (25850545090104, 25850545090107), (26150429721354, 26150429721357), (26451362106577, 26451362106580), (26753337547333, 26753337547336),
  (27056351403144, 27056351403147)
]

def supportGridRelative527d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative527d160n64[i.val]!⟩

theorem supportGridValidRelative527d160n64 : supportGridRelative527d160n64.Valid (527/367:ℚ) (527/367:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (263/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1173593981437/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1620738521469/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6173593981437/5000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6173593981437/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(263/80:ℚ)) ⟨6173593981437, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13967926484343/10000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13967926484343/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(263/80:ℚ)) ⟨13967926484343, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (263/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(408340481/341900000:ℚ),(382364577/170950000:ℚ),(71317/100000:ℚ),(1173593981437/5000000000000:ℚ),(1620738521469/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560650_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_0_valid : cap_relativeHlawka320Band1BoxCap560650_0.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_0) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(130557/50000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_1_valid : cap_relativeHlawka320Band1BoxCap560650_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(2281851/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_2_valid : cap_relativeHlawka320Band1BoxCap560650_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_2) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_3_valid : cap_relativeHlawka320Band1BoxCap560650_3.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_3) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_4_valid : cap_relativeHlawka320Band1BoxCap560650_4.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_4) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974763175729/5000000000000:ℚ),(2280157/100000000:ℚ),(2280157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_5_valid : cap_relativeHlawka320Band1BoxCap560650_5.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_5) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(254127/20000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_6_valid : cap_relativeHlawka320Band1BoxCap560650_6.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_6) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_7_valid : cap_relativeHlawka320Band1BoxCap560650_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_7) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560650_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(2281851/100000000:ℚ),(254127/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560650_8_valid : cap_relativeHlawka320Band1BoxCap560650_8.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560650_8) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560650 : ChartReplay 64 123 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative527d160n64 (by decide) (527/367:ℚ) 10991863554587291086715029447662279348558778978545505445289972301980048140953204286259645159378538496413102198745063065628790394442533575873999924855187967691146019839146406750527029288447808983747707340047815280747158716202506876181875240570230955205850437028973555274294275859198772270846430955597469367914123169190661375221223592846137007358960429015912620159154396534012957432471351194624006326720797718619629627329131218127923896338824879060699124043482165296109613666732288481518454307693894422797637077216517052610942295666705634432435233384909473504971183156759122757811364684136468492399602987258807183060749164262866240050293217935683482693532360906797522431498419166955193737260083800004206940476829955130829790431358234572831803706977005579489985601894719383695180536782583937212106046994836743261096725764895460625158881925123885430710432702564991289124718608627451699367846182170775639254829239150388205224580892896367563040568649236304753174008276482631246544161828247255825446288189345669204778752765075265250542792751068678615285632064832369743173198476401423234129395428346521542884629237786953327404520911205620743704600164750208657402234462014620130691667989213966152627173754520989836896715407076357227225021137756402084722572149536388154618354160782257666757012788340106025951338360881859381609072336771944531994366815326763836200961513912670181214189455886491752781874794844184054092488157148946852530260354459246895543022745065292756470271749128172037397824582661965144920613058238902119371917611388020110738676961923824881629514432248085934038082424489981109288021580736281058873884689044096666511797141228891051073794625524847076403889337781765813046597825830533780475456777091577648525597424979651271178777169834872196914429532017262024849910060612428565936723453408588673016000550841549087871626062419440699187734802670236860979470517197360910961043250869862585837543274325870984945637994338671229617376546132502509351950306310693850927257685219506693441327852210305005997191304446808088695073360605048749525668515468417172461180588041497955773589540311091923809714895052281038786387553804336923311779591973030945851682923924829981347864752158029757749894944446995799672666173583264053210047887673334375030223804867042464246484073000856719871236887757572226702364357021897921119521904911505462074657449694638027772242673804576147150478180179647146419180214676864494787624222671473657869209962650430905089007638202765068012257874625171551520042783332805708561145627211068449089629908058556503864343979745655667537675499574019093960735545920840615448870412800526673209854614580614688005133825339664577690803437455567504244144421394782012578086310317005383868374225987655656907160738779522742441170984557308178942154003436212308584861220228657373439460373260830303025468407977210982693779416731213955562887506769131996655591056979816769490641234483778192074245983677250100901300777957075261397217651453277371835878335175594753540680385524425381771058929332523213798483890105017854131420979026456914932613490092258025367394298397023747388011733042700444657781551895495262232125591104084751597130541832261300052577137933346024798428679033856900314374972348433837 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560650_0,cap_relativeHlawka320Band1BoxCap560650_1,cap_relativeHlawka320Band1BoxCap560650_2,cap_relativeHlawka320Band1BoxCap560650_3,cap_relativeHlawka320Band1BoxCap560650_4,cap_relativeHlawka320Band1BoxCap560650_5,cap_relativeHlawka320Band1BoxCap560650_6,cap_relativeHlawka320Band1BoxCap560650_7,cap_relativeHlawka320Band1BoxCap560650_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560650_0 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615399327652028010004341935452139384094122399056311672174486221997478454727628073171211624256386137750729424903644915874814487218358112745974517619021857956252701570020887749549700510095813479381421759764321446427700670465519378583578341057573120 (-3559263001129345899860189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_1 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615358251641244412928946524873558996188861874363523061232256376357891265447508946499080868314280698952808472738485320903248929295004559764207325667741588120026089305995584025964328154106459541655553041210218997168531760058542776593382816855699712 (-3559222640062269967619187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_2 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3617018092343334610639208674614088657643243048127322094810801999756743679300185470826055843186983226476014984686648946253975761212380786801650123151671337207087299196547658009752896817738818120363366300117494321413018296838221255184994238988402816 (-3560856729017853007785189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_3 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615200667706404217998316053067421564715692500839074861130035032350686899863924773176157095099635761513754001243435187019026639876294383180633709609436752951881245448347364670290408766639352148867524360483101133072956062697591645140595503901257984 (-3559067448274728077819187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_4 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615200303049364919724758614307090903452241743800593993306124427470687532933741401761163988253777429820884530620980824106714392052091437270609019758135437730736960122481684038224273589549932032167553300549077091244359968582620551594389167390404864 (-7118134254729084756446181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_5 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3617001552541909772010667844195076742760327018306865649344087322901897143889925558159979521134300217831892239520667395334577645676613812293533054147976994057631769510730653180821469443109188688460878929578543342919688451837439029404418213941424386 (-7121680724114552144696181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_6 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615367081550981386042885584157918257909808801907967263632768266218352330610812367754600143477963413387938843442466902173742736100724224585498758098981015215755383022184448319883255196515124137650294390593588191017567208323357846819910299976544512 (-7118462624694067425960189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_7 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615044360071202374068435595676574884986882170718399091666650059434141737417916615026143057318798117647032352135316343612275852198594479115964915965210649389670757947947642577026821511512304674227366923948724718021019496124872728712902369304514688 (-7117827145913725244696181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_8 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3616984543895719497339608775140460326704126464419767937758013628322628754774074405230123434680188939560105721273919061137053130257288524421542469688991636377914145241954031974031968285237790867437146812820552318567707900266277043867199308749156612 (-1424329461830796365105637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_9 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615672377633668080664231961119700008572735643998069778520812199021581271081745026719929192256001374713644413263808531854754451373834360891598386946082904163362622840721478120488727279034116736158352277185664064153006727887578185942210091688210688 (-7119063630223540357715751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_10 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615525316659105070540868523649406052416391148962017470457368972340262075995386891465920159853494761876131639776434355820062549986874091689236769880142442633150778579799272903821964633587289214905062800325896799512948845589213533481177735848079618 (-7118774261284525349039811/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_11 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615651279619251475180457204323600940383347448179276680267040169255823360711007650364789218352123237377476891358932311994838154667074727311197277243719535025689485141587764847350325926424508709461022648614299403896938549096420208615010867974582528 (-7119022163756920791333747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_12 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615663443536205508045354734074623366370867574538290491438430334000003848131955415446729046536849948958824913700038315382789541752801051272651838243892077722271136788013772196836111827434796971161796935186497077979780502400746997688644098699899138 (-3559523048876627582511779/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_13 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3613879749675409987775395031825242721698795765768579604034114188080304440603201251323020124947136752217669516967652615266050164221011368387339281051162893386451010598654592487825010041298780287282561617444059214076603312395885298784106132815302786 (-17788835521335539967/4273750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_14 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3616597694870887436643567070811891238967836927908671435986175690528049886493947469940558612870938688040703791768622274417093760599947817269739105990650496462948770892512016006897507463809842922804391534390611879797943899328338008081752846986457351 (-3560442787341649073660189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_15 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3614440488014124625264265292071969211098830514978969275723923722990165348569121097276634514907591612854983554631780437837612962404179901057127845726737388514767237041661581912496384168993594561872238075638389445860334829856541753639681047153160452 (-1423327632764410009495637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_16 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3615514507182583758200543743272694572823081108654682004884222362647163390910591976151518801529647985487362366878768182321386206469889055229312730530548893171495787878125774333542684188846597071482506758164165272414157553820064638137670061218935044 (-7118752960546674828129627/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560650_17 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3612250982962453131704000134446567854292627634093075489180900556304834548411311200053032135448597328739691990628768647226645254774158366374736857404192109133313221712306894164328436554864645785629095432086623926342167887128886073771357535254347906 (-3556163533026189269295843/854750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560650 : ChartTree 123 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560650_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560650_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560650_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560650_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560650_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560650_14)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560650_15)
          (.leaf leaf_relativeHlawka320Band1BoxCap560650_16))
        (.leaf leaf_relativeHlawka320Band1BoxCap560650_17)))

private def supportIndex_relativeHlawka320Band1BoxCap560650 {n : ℕ} (start : ℕ) (h : start+n≤123)
    (j : Fin n) : Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560650_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560650.support (supportIndex_relativeHlawka320Band1BoxCap560650 0 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560650_through123 : ∀ j : Fin 59, ((model_relativeHlawka320Band1BoxCap560650.support (supportIndex_relativeHlawka320Band1BoxCap560650 64 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560650 : ∀ j, ((model_relativeHlawka320Band1BoxCap560650.support j).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560650 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560650_through64 a
    rwa [hEq] at hValid
  by_cases ht123 : j.val<123
  · let a : Fin 59 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560650 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560650_through123 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560650_0_valid : leaf_relativeHlawka320Band1BoxCap560650_0.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560650_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_1_valid : leaf_relativeHlawka320Band1BoxCap560650_1.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560650_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_2_valid : leaf_relativeHlawka320Band1BoxCap560650_2.Valid model_relativeHlawka320Band1BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560650_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_3_valid : leaf_relativeHlawka320Band1BoxCap560650_3.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560650_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_4_valid : leaf_relativeHlawka320Band1BoxCap560650_4.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560650_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_5_valid : leaf_relativeHlawka320Band1BoxCap560650_5.Valid model_relativeHlawka320Band1BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560650_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_6_valid : leaf_relativeHlawka320Band1BoxCap560650_6.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560650_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_7_valid : leaf_relativeHlawka320Band1BoxCap560650_7.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560650_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_8_valid : leaf_relativeHlawka320Band1BoxCap560650_8.Valid model_relativeHlawka320Band1BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560650_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_9_valid : leaf_relativeHlawka320Band1BoxCap560650_9.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560650_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_10_valid : leaf_relativeHlawka320Band1BoxCap560650_10.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560650_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_11_valid : leaf_relativeHlawka320Band1BoxCap560650_11.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560650_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_12_valid : leaf_relativeHlawka320Band1BoxCap560650_12.Valid model_relativeHlawka320Band1BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560650_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_13_valid : leaf_relativeHlawka320Band1BoxCap560650_13.Valid model_relativeHlawka320Band1BoxCap560650 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560650_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_14_valid : leaf_relativeHlawka320Band1BoxCap560650_14.Valid model_relativeHlawka320Band1BoxCap560650 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560650_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_15_valid : leaf_relativeHlawka320Band1BoxCap560650_15.Valid model_relativeHlawka320Band1BoxCap560650 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560650_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_16_valid : leaf_relativeHlawka320Band1BoxCap560650_16.Valid model_relativeHlawka320Band1BoxCap560650 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560650_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560650_17_valid : leaf_relativeHlawka320Band1BoxCap560650_17.Valid model_relativeHlawka320Band1BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560650_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560650 : tree_relativeHlawka320Band1BoxCap560650.Valid model_relativeHlawka320Band1BoxCap560650 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560650_0_valid,leaf_relativeHlawka320Band1BoxCap560650_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560650_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560650_3_valid,leaf_relativeHlawka320Band1BoxCap560650_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560650_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560650_6_valid,leaf_relativeHlawka320Band1BoxCap560650_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560650_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560650_9_valid,leaf_relativeHlawka320Band1BoxCap560650_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560650_11_valid,leaf_relativeHlawka320Band1BoxCap560650_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560650_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560650_14_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560650_15_valid,leaf_relativeHlawka320Band1BoxCap560650_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560650_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560650 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560650.orders model_relativeHlawka320Band1BoxCap560650.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560650,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560650.orders model_relativeHlawka320Band1BoxCap560650.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560650.orders model_relativeHlawka320Band1BoxCap560650.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560650.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560650_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560650.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560650.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560650,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560650.signs i (model_relativeHlawka320Band1BoxCap560650.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560650 p (263/80 : ℝ) (527/160:ℚ) (527/367:ℚ) supportGridRelative527d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative527d160n64,support_relativeHlawka320Band1BoxCap560650,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560650 valid_relativeHlawka320Band1BoxCap560650
private def cap_relativeHlawka320Band1BoxCap560651_7 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26771/50000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_7_valid : cap_relativeHlawka320Band1BoxCap560651_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_7) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156016421791/156250000000:ℚ),(1457229/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_8_valid : cap_relativeHlawka320Band1BoxCap560651_8.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_8) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_9 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249675364953/1250000000000:ℚ),(18763/4000000:ℚ),(261289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_9_valid : cap_relativeHlawka320Band1BoxCap560651_9.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_9) (p:=(263/80:ℚ)) (caps:=![⟨(1100159257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(156016421791/156250000000:ℚ),(1457229/100000000:ℚ),(26751/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_10_valid : cap_relativeHlawka320Band1BoxCap560651_10.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_10) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1100159257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_11 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1996491450463/2000000000000:ℚ),(1457117/100000000:ℚ),(18749/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_11_valid : cap_relativeHlawka320Band1BoxCap560651_11.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_11) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_12 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1249675364953/1250000000000:ℚ),(18763/4000000:ℚ),(26769/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_12_valid : cap_relativeHlawka320Band1BoxCap560651_12.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_12) (p:=(263/80:ℚ)) (caps:=![⟨(1100159257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_13 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994806262383/10000000000000:ℚ),(469039/100000000:ℚ),(469039/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_13_valid : cap_relativeHlawka320Band1BoxCap560651_13.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_13) (p:=(263/80:ℚ)) (caps:=![⟨(1100159257/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560651_14 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9954127648653/10000000000000:ℚ),(1553237/50000000:ℚ),(260571/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560651_14_valid : cap_relativeHlawka320Band1BoxCap560651_14.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560651_14) (p:=(263/80:ℚ)) (caps:=![⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560651 : ChartReplay 64 245 17 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative527d160n64 (by decide) (527/367:ℚ) 2851809911792954979209115044557578729907753986523193148889733657457482814217919702391404568938370993170925375030240119387010530148709121886870567491108794959815045557283368318189532697292271633362836641928182907451867127385383994490847068821606253284355522719825672653061563787510946800327601644725874219693004540347959593742650533190124695593143624907400536050402461798361009149733893566657963697046295354730941147054687973057855064206304348005629779182991661729940239628124241010657721100759123425640050326426309062583916554491861362309902325801144477434408315968519474047840297382635961102647099446220997978115817462375387909682086694302990671572886475554624625194245462375731710715682130141509779654241068592730371479999425366306124040938095248531157423078809687097702757394582722937869716591979302109592421945881634647335675920829694366136724219328747871866121302388079301147417101969878561954653988483732121311842813040895280801484341187644386721306093665758222294682943691357487180951691965860481347378433254981940004470951742257652639606848837774136730731741961352540374260581295269197024736398643793229996068106026463914974753008776694948910910179996356107725213056931699138087639076567274956116662805286649636620898366390607244484052576904990962691930041047432065977931939671066131104445932346147663125948323327604446429445071565730576114498380202248628806499863182201554063273037194166867403897718453760503942797941888424884820754350467621043645203032395309151840029338652676363860077241092842430481065847157862046914187709989187619382124639906580651766477181855219755718327087345326567409637390398730038720470409858709531912842737760767015565574596392541742646436715529208231060593508589187875633773965201895983336782970079408272883286126430125356739635522005138688844940570285988142477131508813532343452146180077985996531248101983466602177511169173759214423630323663803754836051142549782148717117735467886121268760963359085291968804180090829538870793962632010629028275835443799129967413745003118569998567260102252816513884981627918592569510217729183024077577057834379634511105115404982821263825195829928036648260855366402148728075019994498536220880854791795186910813769407037442319421288349680210110720938518598016646908005596620541881729264474355196525534649078802420889878508685589320890227284677077640133244133056492085834982217582561827651709497128087439192074080637906811382751394685580751360998731654138159601278417362078662838058284187627855607166415633244313910420057692561063235119165667484058316619043092210416619417081280689369852535559073728070776136354786441610517557544651117766879733022952933467024248388498259697840619564639073401180943440308371419048832674141144568672301519941234612717250689388001758882198315465647567946878582200812948780993048236675570699842713533064786397434255158358998535215537147784001456842888415833475642759844448605607286471367242653816576759741925059116981081458070447803310904825753651716499779596874643493442882392655142860420579023818737745783142983926400232938062139006708533696010310771791680032143239495378815662343033428058749372240979752065794241520825942805159244941471837898009909697600183512454678475631768926400687149868433868443002232738904872009022946339061884509673355088990309937268964813000436505271008171164068125618638941281908528838902724244093294487481572572001075329441285836509728936688712737884374044500972753378006606628937492977560107777138479341459831357015578195605076655761677565689933274251320925317295304554118132966177379746243185272930422038427190499091252712953646366695460983542004279477390579480464629647953237484871114844056121092797396149083744157739026389366851808792436949245058008182363362364124635182927197686288016967486606923052940640615022302321849711452423114102888635820813193358371220435416330273316976789370458878629072574284629209141044874307598892301756812338105065558202198745481313763034577066980291489252655840686445267652976750763490590761716692413092385691366610259583795000220916658514124859616868551815809542048740729834536615941959996738183035927301733814461664912375736798512637397349949622507613195077996046084618398614498526526692593986570172699180182928248917656581612483043896737812164692264527157910787554917939565837420378394393831589791693428085450513190751786176605760046992540242861900288645584625057573578242650939666542500978624382131484399522471374284495786714024538390590393636786998190289611654759047150200329465379863940006957869462010486303620693132951095303779547401137046905897246972634271101944966643150472286963076462379798268316070929572000875829333867352062302647883045068064716260714585651576446829582704663933733151703859239020466137450730328780022746207838346223046967846340722454216826869621782330088069723297006135905187268560665910099009258691157435085344429888011300054651639558310189152009595370113511846826214696350807399642420704048882532487908003168841960257064857682066194917297773340924232433433013357188974896417177665455016640132682867892673035659035180999138933660118058444862752045543082411320797189067742489202256390645632150156281888795268984294516013266827116091014566678876582285206832621945767043276936721722354542656641474830037857115166694015930374549403530373608317697242202420770844283812913715094577004492409676169661002634074615109097383742507179220354298528810187030795951725621415351937194040100027316610489540652515734228386071156506615842236259822351502216372765734335428169014709553891438355426031102337868203713800596749215521725804413430533355507717609797238850860851181197832906409176248246128577886104990760328784411446386036900844241446307788531535742822617156688837450118570781552945462344656412491863522934582756785037269677866806274062796734126421744777823393339637554276059070835529943804662108464810652645867270207144291150799146192168059826669299840578436174181768598354376089978610469228858224922521313774080723427534904624207753952003779844380442526021312228672006798192453140235464972017854594100083194748724271362000359992730863263650960558914469515465203504873561256372697120757389138656263050306457249284928512876177693740274059102853697500906348634811251144281854236894284902176387854879973738633043285681975905004681555469771746021206328481881970663012746474534356133569169975595673473985729508285643223187205617562101771852982074539768781403754791140 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560650_0,cap_relativeHlawka320Band1BoxCap560650_1,cap_relativeHlawka320Band1BoxCap560650_2,cap_relativeHlawka320Band1BoxCap560650_6,cap_relativeHlawka320Band1BoxCap560650_4,cap_relativeHlawka320Band1BoxCap560650_3,cap_relativeHlawka320Band1BoxCap560650_7,cap_relativeHlawka320Band1BoxCap560651_7,cap_relativeHlawka320Band1BoxCap560651_8,cap_relativeHlawka320Band1BoxCap560651_9,cap_relativeHlawka320Band1BoxCap560651_10,cap_relativeHlawka320Band1BoxCap560651_11,cap_relativeHlawka320Band1BoxCap560651_12,cap_relativeHlawka320Band1BoxCap560651_13,cap_relativeHlawka320Band1BoxCap560651_14,cap_relativeHlawka320Band1BoxCap560650_5,cap_relativeHlawka320Band1BoxCap560650_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560651_0 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616600169329368262354785057864861616968433698358683639321814302093482480221359570130101210161548791418906354311197931335390419370318867830250686910292181696912999394789224578310316678498260731648917498746849067225179602705377327824520108394492160 (-7120890491485807786230567/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_1 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615512136911827570410990512102224152462462666082004542556676419956575840090075856002353327137512120109448376344084503348513983009274693336238137680322519022153643209717956323305918482211637346769817728099991677602848013649616827436501887904461056 (-3559374162951745168694187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_2 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615549514258355782334137275286606571474997604609668170289616668283577003718068263609022915296594584245793244804095989941732449790881195246211573395186124093849552203639449461598212492869240438482128475567251028233160182579157228360407977826041984 (-1779705434763022453729499/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_3 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615126512092769957888691407501820921157230390088692529046496969118706787568912569621477469312700816000358329172486399953029873513192217304629849475029024507240823104678894269756155757281684921232467804471571215577626451686524774248368083212193920 (-7117988865002455629596181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_4 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616442090502832227085959898521455400250580748443953896783682822892885107024880238748123410678026954464382042733536111274351885667113328317023844529484379511402683120202400230127688853946893314499358665271947369780757030707919603884874684535222528 (-1780144824375456386483001/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_5 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615391617760340292733939877378107230667073246499230660275308254532429375150508571773670227645910632696478792782430719022333552136391743248866530549025122369905142990674030765350438156836863637403161495381676927381710326988174739488598984621109504 (-1423702205593127180865637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_6 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615481479673595345299727133484344458604985658669154766180497967528434104171276284223846993774042346077014383784590100313681958821562814671166595396717822926807691043903489187367476174783432338980375406654947118785991893478081533240093597555806336 (-7118687832755215712246181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_7 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615050507147007732858912727899529460913486485753429139706462603370068298063030684323918020403524450406201648474095919372421218513403302873707300754720572614350425695071343723527983138239282079727841119038398259371710156166633276712388902424490242 (-1779459831700312366138497/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_8 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3607681361415283661400483633586483711939721261939912695882819947092878521339896470616190356094772892931926711101636597021402781120606291202370621532235941494078468153677721076092252300436912312984711236341598022773417743038829576698119397243015298 (-355166486811849277765047/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_9 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616963159365058016860484371140191567018783984601060035028223607796023370319113148666577764288731405261426422457993069173360156644199921844062123541030072363626978354902434699769336323228049608665534714674260863057111657960151725529023197682413830 (-356080259293549091507547/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_10 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616948078191789771343751947350345901875088845152578470182199884142293627371460046028963322736284392888367541626190925110849619827469600304677270382867804901338493346412588973542850197690160880341077413379690753449792633133039749489208861122285697 (-3560787802329527170697157/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_11 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616813129040318464248898702906208138081991486605599249067074814450617781564089308067081891907057294636218238229881119502321465324209528368301587910367668852103905484737029313382746584635310095668199569971925196389755732976361524017807442927759625 (-7121309812965487880183061/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_12 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3614532095071782720254173374617289071082104654821787518552407885529719663876359511421055048787892095042555520548205271344030469751835543853531669692507827463469874687724759963749124054750583958900578843379586410665138991549229469053207632089788681 (-7116818530833404201210189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_13 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616813728119739462118917629121981498682077801726922675146701152071335328741855462890795470226185469824253356289936056322344413560687299390506339904204574066116280416688070615092530387690481142068577713730410729632692798556656996923780009943970060 (-7121311059064930416685407/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_14 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616841962993353747727272044877319189791073841201289288437729170384913764834183110974474414658848512002568782035976960032065405983028792926760684429944396113274656589314637626425201609346836933959797955987510716432346798664455633161230302201327884 (-7121366531344579243420387/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_15 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616957012289252338132918923284376917066880302916104723550569431578030328626797281220644615988426498283332854218275315018836680211118036803884254670168756874243634911978743259289452625109675606717469447629849211268634415468667863444096472681971842 (-3560796602463739013553429/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_16 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615022767165089577185142847913830327327789546030827850391083955719386538815303955283394709999982372407284385693815043526489730176104696481081191231667943266227120859397116787552700591469490098302340712576311516713241394045464019910532887889391872 (-7117784578720721003760189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_17 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616733529618025562855362506174228122872286771435428551040725354922315445551782738530968199903093552218653861873417592293088550704771756597403022828585380138384162119900369735374933552979443121210976938449386733920748534260850556161074323785515136 (-1424230629709087496375637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_18 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616930678841628934262147828512503515723693665499530193914979481619036209239168036256116953938658388245872358977395330318792383123135051674670738229869736209487110818469276408069437669198155758242983325811475088773327666514363238219626823581253761 (-7121541242015489290808061/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_19 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616859284202720777836534469119853702751163318958500689978049710962770126621187607667840315346173800043155477463358478677103174763700248574343707045963003134178007161457365655836910992007901256689364936950266724637112772630670624615978958556573961 (-445087542157985599792121/106843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_20 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616866238733398764706240007885490651731579163590278218293524497284609498924729256659744813548701606701850597681794436506853396002042367041817935442875040108404143465435324697592013167265742811884092101596128593177481532656400920081815800754811148 (-7121414369514862557760407/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_21 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616894760123257814174758952342351139981146926825275777171151506651930358358317478222175538128078348539707706101404916658625548513487761467214951281758478522292761441733769452294931184065829095321872573837108570655944188628634836070267651780325644 (-3560735203534700019087003/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_22 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616775204708231215645635574546185437543941459416048676264393404677984647170982441525297290325991928593154078048465416442913823721806776959808486981231403375399989580573323984465902233480693695296965723683176775682561742520888541207473834179399810 (-3560617580236059563878961/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_23 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616851522217170245771845516418187369718711756095980545433916705515261410923901102334280973778918943602935076375270095894190954516174295000212682347199868723368348827636549112974190256001833131395983923819642899571140599674055348543453999554551938 (-7121385361486321687145457/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_24 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615322958049226427011579686974133860040766275609864437222464921208657856611194452191262234650284532019036784328082509614093720448897987893639909936737025025205098968329195359721771671225598329402362801568930401826435262272843967488290989006729472 (-3559187860828456313379771/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_25 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615765130756306459632038474577995749812684073214809688361933597442635676806859805033041974282828882605657240271388565688042264138869490045442966995741790672451136252520655560111241557449430669140188337037182912992554520411636008205677223594766592 (-7119246377401035342575417/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_26 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616970374365049541036478875048118407661963618461900384568451855470342685523234451482322913277435372941275457605935274161120296490655185635816288023303141096670607802830006369900417860678575012321892407953781041630871192695513107197276498285273216 (-1780404870379235895913497/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_27 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616475508715790644102515624594173495036742523419034352775291061432949086089678985136038244414428739953348357558478443213855995656208306932620733116195886388009956838606362761098475489634151579232321427190982843354174825911429408394854304904720640 (-356032248494242845156297/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_28 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616123875142181712950956699889550568379712707291436645543848352787509368203856430212842589345982962603820232233588451292178364394029845698363711596467696715558035083943656851525005740375581800851845044451340878849352571814801928096180958480978048 (-3559976314647147359336779/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_29 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616702716098204731166475166049552308367652541302023769979788905082086566270821036072764841661933515057127942810932600159812497035750236432412624419675255893555533815355536811836606512506093883484922413761749683408026421512849894916010292491137280 (-7121092368795161140083747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_30 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616379421585935534400233591755232401238795224365269081104451670973660727478816462618319877917549961570594640248766629427162075177644663989198342806654908287750003241789230338932035011011567181052247826761714347035967766568108623986194183289385218 (-3560227970334307490445777/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_31 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616905777975231484871814565312949183355956922893253554442297918904473878386542020780852120183603334610949725918211976813965565363527676754345963894533570817265858429930659481454792127791241820544010828281962581758443680390758112781833570294575234 (-7121492129422224132221313/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_32 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615883279637039438746643622752389034220203393194952149337053025246606813338482745947527181481663586542731732864832594298767774661784576475423708783664394909820395848540707833309360795978002220125576273049434962991646800078561021123455814497022212 (-889934884110500261966999/213687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_33 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616298571910937066071649527158256368939280640556102239465425990930979790685581915897284052437650272539711858840467096810222920328274075018004404304668058625744977809871730131024615537120882337931980201523469459916902989935895141540669658436284676 (-7120296767989448192433747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_34 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3615504843771042011332854231059134999569373898909526281696677226409246733331203097020000678410647825847542535019393038562125928160796583212187052529921896419769621194108868368373436368004450822144311435280718393175688549568053674083778041607172352 (-7118733862818458794946313/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_35 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3614881019764528678316968759750946560368518805448851844008716941297034022825443468491925480262609777912776425153744556382565948498294486915186351746340268314337512131018541696166395630971624937257968218220131482199621550504009106885645376702984450 (-1779376400786016625446531/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560651_36 : ReplayLeaf 245 17 := (decodeReplayLeaf 16 3616378353661749476418503015657980843485210993956563397420036603676377022926888042818039314521451985553503222150560327385750355628098517061531112239122195140232288924338899424197640725096076041398535466220159782094843706600278848149875222496034946 (-3560226922470990777165281/854750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560651 : ChartTree 245 17 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_7))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560651_8))
      (.leaf leaf_relativeHlawka320Band1BoxCap560651_9))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560651_10)
                  (.split 2 true
                    (.leaf leaf_relativeHlawka320Band1BoxCap560651_11)
                    (.split 1 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560651_12)
                      (.split 0 true
                        (.split 1 true
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_13)
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_14))
                        (.leaf leaf_relativeHlawka320Band1BoxCap560651_15)))))
                (.leaf leaf_relativeHlawka320Band1BoxCap560651_16))
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_17))
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560651_18)
                    (.split 2 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap560651_19)
                      (.split 0 true
                        (.split 1 true
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_20)
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_21))
                        (.split 1 true
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_22)
                          (.leaf leaf_relativeHlawka320Band1BoxCap560651_23)))))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560651_24))
                (.leaf leaf_relativeHlawka320Band1BoxCap560651_25))
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_26)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_27)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_28))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_29)
              (.leaf leaf_relativeHlawka320Band1BoxCap560651_30))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560651_31))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560651_32)
            (.leaf leaf_relativeHlawka320Band1BoxCap560651_33))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560651_34)
            (.leaf leaf_relativeHlawka320Band1BoxCap560651_35)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560651_36)))

private def supportIndex_relativeHlawka320Band1BoxCap560651 {n : ℕ} (start : ℕ) (h : start+n≤245)
    (j : Fin n) : Fin 245 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560651_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560651.support (supportIndex_relativeHlawka320Band1BoxCap560651 0 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560651_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560651.support (supportIndex_relativeHlawka320Band1BoxCap560651 64 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560651_through192 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560651.support (supportIndex_relativeHlawka320Band1BoxCap560651 128 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560651_through245 : ∀ j : Fin 53, ((model_relativeHlawka320Band1BoxCap560651.support (supportIndex_relativeHlawka320Band1BoxCap560651 192 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560651 : ∀ j, ((model_relativeHlawka320Band1BoxCap560651.support j).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560651 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560651_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560651 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560651_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560651 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560651_through192 a
    rwa [hEq] at hValid
  by_cases ht245 : j.val<245
  · let a : Fin 53 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560651 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560651_through245 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560651_0_valid : leaf_relativeHlawka320Band1BoxCap560651_0.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_1_valid : leaf_relativeHlawka320Band1BoxCap560651_1.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560651_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_2_valid : leaf_relativeHlawka320Band1BoxCap560651_2.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_3_valid : leaf_relativeHlawka320Band1BoxCap560651_3.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560651_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_4_valid : leaf_relativeHlawka320Band1BoxCap560651_4.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_5_valid : leaf_relativeHlawka320Band1BoxCap560651_5.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560651_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_6_valid : leaf_relativeHlawka320Band1BoxCap560651_6.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_7_valid : leaf_relativeHlawka320Band1BoxCap560651_7.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560651_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_8_valid : leaf_relativeHlawka320Band1BoxCap560651_8.Valid model_relativeHlawka320Band1BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560651_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_9_valid : leaf_relativeHlawka320Band1BoxCap560651_9.Valid model_relativeHlawka320Band1BoxCap560651 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560651_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_10_valid : leaf_relativeHlawka320Band1BoxCap560651_10.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560651_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_11_valid : leaf_relativeHlawka320Band1BoxCap560651_11.Valid model_relativeHlawka320Band1BoxCap560651 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_12_valid : leaf_relativeHlawka320Band1BoxCap560651_12.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560651_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_13_valid : leaf_relativeHlawka320Band1BoxCap560651_13.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560651_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_14_valid : leaf_relativeHlawka320Band1BoxCap560651_14.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560651_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_15_valid : leaf_relativeHlawka320Band1BoxCap560651_15.Valid model_relativeHlawka320Band1BoxCap560651 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560651_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_16_valid : leaf_relativeHlawka320Band1BoxCap560651_16.Valid model_relativeHlawka320Band1BoxCap560651 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560651_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_17_valid : leaf_relativeHlawka320Band1BoxCap560651_17.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560651_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_18_valid : leaf_relativeHlawka320Band1BoxCap560651_18.Valid model_relativeHlawka320Band1BoxCap560651 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560651_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_19_valid : leaf_relativeHlawka320Band1BoxCap560651_19.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560651_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_20_valid : leaf_relativeHlawka320Band1BoxCap560651_20.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560651_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_21_valid : leaf_relativeHlawka320Band1BoxCap560651_21.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560651_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_22_valid : leaf_relativeHlawka320Band1BoxCap560651_22.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560651_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_23_valid : leaf_relativeHlawka320Band1BoxCap560651_23.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560651_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_24_valid : leaf_relativeHlawka320Band1BoxCap560651_24.Valid model_relativeHlawka320Band1BoxCap560651 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560651_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_25_valid : leaf_relativeHlawka320Band1BoxCap560651_25.Valid model_relativeHlawka320Band1BoxCap560651 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560651_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_26_valid : leaf_relativeHlawka320Band1BoxCap560651_26.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560651_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_27_valid : leaf_relativeHlawka320Band1BoxCap560651_27.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560651_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_28_valid : leaf_relativeHlawka320Band1BoxCap560651_28.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560651_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_29_valid : leaf_relativeHlawka320Band1BoxCap560651_29.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560651_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_30_valid : leaf_relativeHlawka320Band1BoxCap560651_30.Valid model_relativeHlawka320Band1BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560651_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_31_valid : leaf_relativeHlawka320Band1BoxCap560651_31.Valid model_relativeHlawka320Band1BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560651_31 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_32_valid : leaf_relativeHlawka320Band1BoxCap560651_32.Valid model_relativeHlawka320Band1BoxCap560651 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560651_32 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_33_valid : leaf_relativeHlawka320Band1BoxCap560651_33.Valid model_relativeHlawka320Band1BoxCap560651 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560651_33 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_34_valid : leaf_relativeHlawka320Band1BoxCap560651_34.Valid model_relativeHlawka320Band1BoxCap560651 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560651_34 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_35_valid : leaf_relativeHlawka320Band1BoxCap560651_35.Valid model_relativeHlawka320Band1BoxCap560651 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560651_35 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560651_36_valid : leaf_relativeHlawka320Band1BoxCap560651_36.Valid model_relativeHlawka320Band1BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560651_36 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560651 : tree_relativeHlawka320Band1BoxCap560651.Valid model_relativeHlawka320Band1BoxCap560651 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560651_0_valid,leaf_relativeHlawka320Band1BoxCap560651_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560651_2_valid,leaf_relativeHlawka320Band1BoxCap560651_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560651_4_valid,leaf_relativeHlawka320Band1BoxCap560651_5_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560651_6_valid,leaf_relativeHlawka320Band1BoxCap560651_7_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560651_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560651_9_valid⟩,⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560651_10_valid,⟨leaf_relativeHlawka320Band1BoxCap560651_11_valid,⟨leaf_relativeHlawka320Band1BoxCap560651_12_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560651_13_valid,leaf_relativeHlawka320Band1BoxCap560651_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560651_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560651_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560651_17_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560651_18_valid,⟨leaf_relativeHlawka320Band1BoxCap560651_19_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560651_20_valid,leaf_relativeHlawka320Band1BoxCap560651_21_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560651_22_valid,leaf_relativeHlawka320Band1BoxCap560651_23_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560651_24_valid⟩,leaf_relativeHlawka320Band1BoxCap560651_25_valid⟩,leaf_relativeHlawka320Band1BoxCap560651_26_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560651_27_valid,leaf_relativeHlawka320Band1BoxCap560651_28_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560651_29_valid,leaf_relativeHlawka320Band1BoxCap560651_30_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560651_31_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560651_32_valid,leaf_relativeHlawka320Band1BoxCap560651_33_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560651_34_valid,leaf_relativeHlawka320Band1BoxCap560651_35_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560651_36_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560651 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560651.orders model_relativeHlawka320Band1BoxCap560651.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560651,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560651.orders model_relativeHlawka320Band1BoxCap560651.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560651.orders model_relativeHlawka320Band1BoxCap560651.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560651.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560650_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_10_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_11_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_12_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_13_valid
    · exact cap_relativeHlawka320Band1BoxCap560651_14_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560650_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560651.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560651.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560651,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560651.signs i (model_relativeHlawka320Band1BoxCap560651.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560651 p (263/80 : ℝ) (527/160:ℚ) (527/367:ℚ) supportGridRelative527d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative527d160n64,support_relativeHlawka320Band1BoxCap560651,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560651 valid_relativeHlawka320Band1BoxCap560651
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (263/80 : ℝ)≤p) (hb : p≤(527/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560650 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560651 p ha hb X h he ht

#print axioms solution
