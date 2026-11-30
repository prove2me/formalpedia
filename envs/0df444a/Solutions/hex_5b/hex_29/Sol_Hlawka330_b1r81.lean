-- Prove2me | solution 1 for Hlawka330.b1r81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:38:29.017316+00:00
-- url     : https://prove2.me/submissions/acb1f505-6db4-424a-9b12-7c3001ba7b29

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

def gridExponentsRelative1087d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222158640880, 10222158640883), (10445747863246, 10445747863249), (10670754993853, 10670754993856),
  (10897167659816, 10897167659819), (11124973777165, 11124973777168), (11354161539998, 11354161540001), (11584719410182, 11584719410185),
  (11816636107590, 11816636107593), (12049900600812, 12049900600815), (12284502098334, 12284502098337), (12520430040133, 12520430040136),
  (12757674089690, 12757674089693), (12996224126365, 12996224126368), (13236070238141, 13236070238144), (13477202714694, 13477202714697),
  (13719612040780, 13719612040783), (13963288889921, 13963288889924), (14208224118371, 14208224118374), (14454408759342, 14454408759345),
  (14701834017484, 14701834017487), (14950491263602, 14950491263605), (15200372029592, 15200372029595), (15451468003592, 15451468003595),
  (15703771025331, 15703771025334), (15957273081670, 15957273081673), (16211966302322, 16211966302325), (16467842955740, 16467842955743),
  (16724895445172, 16724895445175), (16983116304870, 16983116304873), (17242498196437, 17242498196440), (17503033905327, 17503033905330),
  (17764716337465, 17764716337468), (18027538516001, 18027538516004), (18291493578179, 18291493578182), (18556574772328, 18556574772331),
  (18822775454953, 18822775454956), (19090089087938, 19090089087941), (19358509235845, 19358509235848), (19628029563307, 19628029563310),
  (19898643832513, 19898643832516), (20170345900784, 20170345900787), (20443129718225, 20443129718228), (20716989325459, 20716989325462),
  (20991918851441, 20991918851444), (21267912511337, 21267912511340), (21544964604481, 21544964604484), (21823069512393, 21823069512396),
  (22102221696863, 22102221696866), (22382415698097, 22382415698100), (22663646132920, 22663646132923), (22945907693039, 22945907693042),
  (23229195143357, 23229195143360), (23513503320337, 23513503320340), (23798827130427, 23798827130430), (24085161548516, 24085161548519),
  (24372501616455, 24372501616458), (24660842441607, 24660842441610), (24950179195446, 24950179195449), (25240507112203, 25240507112206),
  (25531821487539, 25531821487542), (25824117677269, 25824117677272), (26117391096114, 26117391096117), (26411637216489, 26411637216492),
  (26706851567335, 26706851567338)
]

def supportGridRelative1087d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1087d320n64[i.val]!⟩

theorem supportGridValidRelative1087d320n64 : supportGridRelative1087d320n64.Valid (1087/767:ℚ) (1087/767:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (543/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1132976381487/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1556598683317/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6132976381487/5000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6132976381487/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(543/160:ℚ)) ⟨6132976381487, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13822551446291/10000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13822551446291/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(543/160:ℚ)) ⟨13822551446291, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (543/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(280323029/227381250:ℚ),(3269356671/1515875000:ℚ),(720403/1000000:ℚ),(1132976381487/5000000000000:ℚ),(1556598683317/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0810_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_0_valid : cap_relativeHlawka330Band1Box0810_0.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_0) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(5071/2500000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_1_valid : cap_relativeHlawka330Band1Box0810_1.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_1) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_2_valid : cap_relativeHlawka330Band1Box0810_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_2) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(384827/20000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_3_valid : cap_relativeHlawka330Band1Box0810_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_3) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_4_valid : cap_relativeHlawka330Band1Box0810_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_4) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(384827/20000000:ℚ),(531453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_5_valid : cap_relativeHlawka330Band1Box0810_5.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_5) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_6_valid : cap_relativeHlawka330Band1Box0810_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_6) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0810_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(531453/50000000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0810_7_valid : cap_relativeHlawka330Band1Box0810_7.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0810_7) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0810 : ChartReplay 64 76 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1087d320n64 (by decide) (1087/767:ℚ) 90498529124000992590636207824927111906258601659476995031701821571316742910789636247266810828873248634553862840780419291070497118158203079521883715234577715796798002307529599811977022668060343757337662077741581846009512537159895377555558439675689644308264743735925703909475087196940678224876540297979872938814635366227263473673136242962866627202705119273291218910989059686426406087484354810513077042393000643778821601945166471329993312857730420754731316826632982560992170936927420607357442577088866679884872506433187807880314219932576873188881488738559554609891907964563945421534824456311886014131781146409786775802188828975846479946935288243800581496520876958503731165059752096185457654037977044715926367272325958511565857590039546062217023773573792629692790642736067517585108640351038345681115107864856564495618295739380806093615865011014043094448902316984112798350606795118957913579589758119106630664321091640856485655666114249139709374401410040482648890858170647207074085394586670077321176702820228813380972063796257771094463132616783710823304862414034423223859727899145300630701937495961734486686378838171484657076803136081276581590580479283170799779432542322494935312326937001547123888708061031502746606825530827495461529167725826264886823090217378115800435824623509959112732196377963754321395301651298100964230142847637805599800083336636081943400670083533604419778285973572920276714151612331861335352040312638789182227200001052329851456447064103828598844455461042355721760822313160033426907292589788795032940618782126348925893278455438695145108006498954458514403615842962868720864934736228900921326144212404970746009398136809741853188892946964089656648741646099369566967497007943394899180779514238272171504921535104544995088951702326958107081920170516839969936172165071395093407795289149304103219577203310423224545335232709814114488653614645508881980209088455987781975707357229999158035677074513402054690605413702006546580783639976392505515048901778887426975251 j.val
  caps := ![cap_relativeHlawka330Band1Box0810_0,cap_relativeHlawka330Band1Box0810_1,cap_relativeHlawka330Band1Box0810_2,cap_relativeHlawka330Band1Box0810_3,cap_relativeHlawka330Band1Box0810_4,cap_relativeHlawka330Band1Box0810_5,cap_relativeHlawka330Band1Box0810_6,cap_relativeHlawka330Band1Box0810_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0810_0 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3817392030239100428344118764052023856729721675680439924595176535447210897234135397588993610838199166973464059947019275636417842709156915921044126022850229102001705690141628637307959328438637022405933096128790658616917195186324393299197905408889088 (-133298372813544927387/30317500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_1 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3812103252916571095154705640744854951555320090730318389716076568930979099982151237685465847930581707296948347998000185316176758086678564949022601436379798435191421641714540042311618529322982268607338857705028208441895168230028258788067382352154880 (-5324547795230381707169127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_2 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3817437820744463442158005646319812065382328500504461063964905284113376500003822947514998832613260353499759941607970060081804424844672194466784902153991541746799938752800031254923175186836562310336804664312686416662409228327815773426563412347064576 (-66649986036522385571601/15158750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_3 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3816241459139320446660543853224690862293241039222856874109865453592888122028747230909515782932213282142220256513865780124800821260478115276454543507722622443728815044353370126242647486775634961524266479917586610721629266338989228883005364886855808 (-33314549543458654412637/7579375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_4 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3815478414284589028806668992865531392447687923212961838767354274149510027173748421935549382407491483479659970747365994202152821445243461903505087204001977370763774798008453103158196271288720028753739028709365866379536524185208417893781254137499776 (-5329262104062584245324539/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_5 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3813591808997917260520727167660782014307109713108311845600444974282720870242508047502617794692501291602485062236227450237073817953497608508938494891156890711730201207537307888854874676226891803428382166766359042978155558569792283495171235566063875 (-66582835964366105202351/15158750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_6 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3817492805816603283105174441053182482061072181360597927480956511364348500238516884451420979702213547838674680612902278649502042371143996002371435348626491261818372954289706072024180520572517338506831848762841047555410916053559692288787119940571396 (-5332075706331917456877207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_7 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3817521926285884103933383384244458465632281832790354552173363901986522473046827981677831039924963545942697189584990295953614992227517581114845194212003029286648472190645312802052874572992100486626214579812036452631212275814779899016540563963121924 (-2666058192730756390161801/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_8 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3817271979932377212300247432697977659300343885220400645149610438132625241774506520871943636664086247931515340856749089968618170389702449258542729846913211287657337461918400769352222793047542030324001246008079940592599863823339673416197020948951170 (-1066353442582237553709279/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_9 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3812862494919321576795497492252322931780224907432814727698126401926634464607504588203699848767033972637591230294808459276799606220822096500484786302165116928323025424118295209633169410985530117283683669943853686184682620165018931631064137216557186 (-133140206687235595491/30317500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0810_10 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3810854068134593267844600824716727769157508628018093064451234205699926983786319887208434195683633035412611719680486173952783596122848030957755342142771749789116300357314573037160267986680094262869563160894418536384466661707360105213497296040628354 (-532280298770986149159/121270000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0810 : ChartTree 76 8 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0810_0)
              (.leaf leaf_relativeHlawka330Band1Box0810_1))
            (.leaf leaf_relativeHlawka330Band1Box0810_2))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0810_3)
              (.leaf leaf_relativeHlawka330Band1Box0810_4))
            (.leaf leaf_relativeHlawka330Band1Box0810_5)))
        (.leaf leaf_relativeHlawka330Band1Box0810_6))
      (.leaf leaf_relativeHlawka330Band1Box0810_7))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band1Box0810_8)
        (.leaf leaf_relativeHlawka330Band1Box0810_9))
      (.leaf leaf_relativeHlawka330Band1Box0810_10))

private def supportIndex_relativeHlawka330Band1Box0810 {n : ℕ} (start : ℕ) (h : start+n≤76)
    (j : Fin n) : Fin 76 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0810_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0810.support (supportIndex_relativeHlawka330Band1Box0810 0 (by decide) j)).witness).Valid supportGridRelative1087d320n64 (1087/767:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0810_through76 : ∀ j : Fin 12, ((model_relativeHlawka330Band1Box0810.support (supportIndex_relativeHlawka330Band1Box0810 64 (by decide) j)).witness).Valid supportGridRelative1087d320n64 (1087/767:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0810 : ∀ j, ((model_relativeHlawka330Band1Box0810.support j).witness).Valid supportGridRelative1087d320n64 (1087/767:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0810 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0810_through64 a
    rwa [hEq] at hValid
  by_cases ht76 : j.val<76
  · let a : Fin 12 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0810 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0810_through76 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0810_0_valid : leaf_relativeHlawka330Band1Box0810_0.Valid model_relativeHlawka330Band1Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0810_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_1_valid : leaf_relativeHlawka330Band1Box0810_1.Valid model_relativeHlawka330Band1Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0810_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_2_valid : leaf_relativeHlawka330Band1Box0810_2.Valid model_relativeHlawka330Band1Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0810_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_3_valid : leaf_relativeHlawka330Band1Box0810_3.Valid model_relativeHlawka330Band1Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0810_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_4_valid : leaf_relativeHlawka330Band1Box0810_4.Valid model_relativeHlawka330Band1Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0810_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_5_valid : leaf_relativeHlawka330Band1Box0810_5.Valid model_relativeHlawka330Band1Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0810_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_6_valid : leaf_relativeHlawka330Band1Box0810_6.Valid model_relativeHlawka330Band1Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0810_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_7_valid : leaf_relativeHlawka330Band1Box0810_7.Valid model_relativeHlawka330Band1Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0810_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_8_valid : leaf_relativeHlawka330Band1Box0810_8.Valid model_relativeHlawka330Band1Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0810_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_9_valid : leaf_relativeHlawka330Band1Box0810_9.Valid model_relativeHlawka330Band1Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0810_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0810_10_valid : leaf_relativeHlawka330Band1Box0810_10.Valid model_relativeHlawka330Band1Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0810_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0810 : tree_relativeHlawka330Band1Box0810.Valid model_relativeHlawka330Band1Box0810 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0810_0_valid,leaf_relativeHlawka330Band1Box0810_1_valid⟩,leaf_relativeHlawka330Band1Box0810_2_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0810_3_valid,leaf_relativeHlawka330Band1Box0810_4_valid⟩,leaf_relativeHlawka330Band1Box0810_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0810_6_valid⟩,leaf_relativeHlawka330Band1Box0810_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0810_8_valid,leaf_relativeHlawka330Band1Box0810_9_valid⟩,leaf_relativeHlawka330Band1Box0810_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0810 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(1087/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0810.orders model_relativeHlawka330Band1Box0810.signs := by
    simpa only [model_relativeHlawka330Band1Box0810,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0810.orders model_relativeHlawka330Band1Box0810.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0810.orders model_relativeHlawka330Band1Box0810.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0810.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0810_0_valid
    · exact cap_relativeHlawka330Band1Box0810_1_valid
    · exact cap_relativeHlawka330Band1Box0810_2_valid
    · exact cap_relativeHlawka330Band1Box0810_3_valid
    · exact cap_relativeHlawka330Band1Box0810_4_valid
    · exact cap_relativeHlawka330Band1Box0810_5_valid
    · exact cap_relativeHlawka330Band1Box0810_6_valid
    · exact cap_relativeHlawka330Band1Box0810_7_valid
  have hExtra : model_relativeHlawka330Band1Box0810.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0810.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0810,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0810.signs i (model_relativeHlawka330Band1Box0810.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0810 p (543/160 : ℝ) (1087/320:ℚ) (1087/767:ℚ) supportGridRelative1087d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1087d320n64,support_relativeHlawka330Band1Box0810,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0810 valid_relativeHlawka330Band1Box0810
private def model_relativeHlawka330Band1Box0811 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1087d320n64 (by decide) (1087/767:ℚ) 579612822901224524154076290683415539976153689062598884297443009843756248013327145035887245913425301509761102788408908722703425534530033691643110420817123914226393508894952336586669626200262623422410484399636435614611360780999940628921702246728422476538628614069320234534008397192417422246416303521798791206268411301489098566083382612502563111546689371669318997493751018965994868888665784027765695532250402298810104762518090103237128969875347094130302619016772417257534551798179971842717221989329664370666949961334074266687900252978201245656456839248527600564837065274434659753449952391112316681928126992153323584284526029738692007589248696229612912548620290270713296227128255715956106400742010131786225394149318085724736119711554111052974173658326697290746908105729885456271314305161836787140757833541393426752805657813801455141196448104256534976705628465151077667022581623374725156954319697296770588102315564176964613098492164096388034269198239748376635797149525335536375832461870023036506673152649197897084272073622292359402274118204517093781201215581331467920955171561496046178357772793201310408173639593441382292789884426109840918842012520494577580262696194671312552668509988878426703050499230689571932370462541553796750326937552992595116583016782427401144976133087845310961643828960575377318608083836423994442287440439295007289230342574296965654538118455108771839070249569410616018351863919104 j.val
  caps := ![cap_relativeHlawka330Band1Box0810_0,cap_relativeHlawka330Band1Box0810_3,cap_relativeHlawka330Band1Box0810_4,cap_relativeHlawka330Band1Box0810_1,cap_relativeHlawka330Band1Box0810_2,cap_relativeHlawka330Band1Box0810_7,cap_relativeHlawka330Band1Box0810_5,cap_relativeHlawka330Band1Box0810_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0811_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3817261170455854851121585032725173616685803834474227626865852322344590328786631557997873372040746189218394509585508255392213397793621395449541775121041843429507368611501698007617535715736404595536016595029173034756678055290306203846530116957245696 (-533175218181796432749/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3812565507807744576995467007140274512447051982036814400753529926826742797694393773308241613685582484340663718803084072227159892220545861359646098426947093427269172603354660778011062408162548109884824251915265035861419868305634070972228812808655104 (-5325193386650382531756459/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3817043574391119077525101385587357250553263369361854155129705974406902599758902895900276512775043310370154806298362881482615020937291137907365259593179752865038582150372169916848432662503263259445611946423468885913302108396434840128764822406041856 (-2665724056026418340297793/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3815858439013400516227350362386432015856218855988905510168319612817675550269467971124013521508126341191677988170821740350529893581466669119924451697001982546260910285584093704700918873441388814660426884542486604876932876565053830229449330142740610 (-2664896417065018215672207/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3815315673057336271200491638252910947826539784682574447335897533350787618426435484389918572938841064373001473212814467914548880710537773935991531350099325969195958628068172138885542003516517983369819493823318248085383960172486367413144715535847684 (-5329034830610299899872793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3817089729553521839438941004082753698075651546192087557867624036864293051219349701746550731891564172541724933456759304275220594296653253815270316259414755760196846255533670461480823855618312792390411088509576818660684494851226656160478916117115008 (-2665756317722635727423199/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3815390063093353220000932534684638614035946285985918556416441899341258957411502506499756811183981428054226450136767003912898117641479558209283391111313615601343343963204112099047282513822607461271312318030155661213235158058214581923469145105088640 (-2664569303890605872848167/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3812982414991387418312688488301910962960246413561793986475029030178658961738323178227814214136427687428982361465909323058436633381339501894028217338842549811759980480023911120233683051559446271368407781102607578955997922780778533563757038586859648 (-1065155148383861642798721/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0811_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3815025041397016290632577645442652558087240026032528298579216447835628137980842146190131353201826383398597748407358923760046825432188391668793139370304972399857624991122612665687751874943385878467099449747688671363134040092607409788822209065914631 (-5328628785065783918007207/1212700000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0811 : ChartTree 54 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0811_0)
              (.leaf leaf_relativeHlawka330Band1Box0811_1))
            (.leaf leaf_relativeHlawka330Band1Box0811_2))
          (.leaf leaf_relativeHlawka330Band1Box0811_3))
        (.leaf leaf_relativeHlawka330Band1Box0811_4))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0811_5)
          (.leaf leaf_relativeHlawka330Band1Box0811_6))
        (.leaf leaf_relativeHlawka330Band1Box0811_7)))
    (.leaf leaf_relativeHlawka330Band1Box0811_8)

private theorem support_relativeHlawka330Band1Box0811 : ∀ j, ((model_relativeHlawka330Band1Box0811.support j).witness).Valid supportGridRelative1087d320n64 (1087/767:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0811_0_valid : leaf_relativeHlawka330Band1Box0811_0.Valid model_relativeHlawka330Band1Box0811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0811_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_1_valid : leaf_relativeHlawka330Band1Box0811_1.Valid model_relativeHlawka330Band1Box0811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0811_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_2_valid : leaf_relativeHlawka330Band1Box0811_2.Valid model_relativeHlawka330Band1Box0811 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0811_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_3_valid : leaf_relativeHlawka330Band1Box0811_3.Valid model_relativeHlawka330Band1Box0811 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0811_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_4_valid : leaf_relativeHlawka330Band1Box0811_4.Valid model_relativeHlawka330Band1Box0811 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0811_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_5_valid : leaf_relativeHlawka330Band1Box0811_5.Valid model_relativeHlawka330Band1Box0811 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0811_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_6_valid : leaf_relativeHlawka330Band1Box0811_6.Valid model_relativeHlawka330Band1Box0811 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0811_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_7_valid : leaf_relativeHlawka330Band1Box0811_7.Valid model_relativeHlawka330Band1Box0811 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0811_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0811_8_valid : leaf_relativeHlawka330Band1Box0811_8.Valid model_relativeHlawka330Band1Box0811 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0811) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band1Box0811_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0811 : tree_relativeHlawka330Band1Box0811.Valid model_relativeHlawka330Band1Box0811 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0811_0_valid,leaf_relativeHlawka330Band1Box0811_1_valid⟩,leaf_relativeHlawka330Band1Box0811_2_valid⟩,leaf_relativeHlawka330Band1Box0811_3_valid⟩,leaf_relativeHlawka330Band1Box0811_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0811_5_valid,leaf_relativeHlawka330Band1Box0811_6_valid⟩,leaf_relativeHlawka330Band1Box0811_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0811_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0811 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(1087/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0811.orders model_relativeHlawka330Band1Box0811.signs := by
    simpa only [model_relativeHlawka330Band1Box0811,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0811.orders model_relativeHlawka330Band1Box0811.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0811.orders model_relativeHlawka330Band1Box0811.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0811.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0810_0_valid
    · exact cap_relativeHlawka330Band1Box0810_3_valid
    · exact cap_relativeHlawka330Band1Box0810_4_valid
    · exact cap_relativeHlawka330Band1Box0810_1_valid
    · exact cap_relativeHlawka330Band1Box0810_2_valid
    · exact cap_relativeHlawka330Band1Box0810_7_valid
    · exact cap_relativeHlawka330Band1Box0810_5_valid
    · exact cap_relativeHlawka330Band1Box0810_6_valid
  have hExtra : model_relativeHlawka330Band1Box0811.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0811.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0811,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0811.signs i (model_relativeHlawka330Band1Box0811.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0811 p (543/160 : ℝ) (1087/320:ℚ) (1087/767:ℚ) supportGridRelative1087d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1087d320n64,support_relativeHlawka330Band1Box0811,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0811 valid_relativeHlawka330Band1Box0811
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (543/160 : ℝ)≤p) (hb : p≤(1087/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0810 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0811 p ha hb X h he ht

#print axioms solution
