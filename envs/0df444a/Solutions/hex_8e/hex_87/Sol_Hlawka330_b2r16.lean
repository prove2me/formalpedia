-- Prove2me | solution 1 for Hlawka330.b2r16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:24:42.999138+00:00
-- url     : https://prove2.me/submissions/2ac033c7-9ddf-4cfc-8ebd-b0512c8c08d8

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

def gridExponentsRelative137d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221391790365, 10221391790368), (10444192637219, 10444192637222), (10668389954826, 10668389954829),
  (10893971456634, 10893971456637), (11120925143861, 11120925143864), (11349239294661, 11349239294664), (11578902453862, 11578902453865),
  (11809903423211, 11809903423214), (12042231252116, 12042231252119), (12275875228842, 12275875228845), (12510824872130, 12510824872133),
  (12747069923228, 12747069923231), (12984600338287, 12984600338290), (13223406281126, 13223406281129), (13463478116317, 13463478116320),
  (13704806402594, 13704806402597), (13947381886559, 13947381886562), (14191195496659, 14191195496662), (14436238337434, 14436238337437),
  (14682501684016, 14682501684019), (14929976976858, 14929976976861), (15178655816686, 15178655816689), (15428529959670, 15428529959673),
  (15679591312785, 15679591312788), (15931831929367, 15931831929370), (16185244004847, 16185244004850), (16439819872657, 16439819872660),
  (16695552000296, 16695552000299), (16952432985550, 16952432985553), (17210455552858, 17210455552861), (17469612549820, 17469612549823),
  (17729896943830, 17729896943833), (17991301818846, 17991301818849), (18253820372269, 18253820372272), (18517445911944, 18517445911947),
  (18782171853262, 18782171853265), (19047991716378, 19047991716381), (19314899123517, 19314899123520), (19582887796380, 19582887796383),
  (19851951553640, 19851951553643), (20122084308524, 20122084308527), (20393280066477, 20393280066480), (20665532922910, 20665532922913),
  (20938837061015, 20938837061018), (21213186749661, 21213186749664), (21488576341355, 21488576341358), (21765000270271, 21765000270274),
  (22042453050343, 22042453050346), (22320929273417, 22320929273420), (22600423607465, 22600423607468), (22880930794854, 22880930794857),
  (23162445650666, 23162445650669), (23444963061079, 23444963061082), (23728477981785, 23728477981788), (24012985436467, 24012985436470),
  (24298480515317, 24298480515320), (24584958373599, 24584958373602), (24872414230256, 24872414230259), (25160843366554, 25160843366557),
  (25450241124771, 25450241124774), (25740602906924, 25740602906927), (26031924173525, 26031924173528), (26324200442382, 26324200442385),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative137d40n64[i.val]!⟩

theorem supportGridValidRelative137d40n64 : supportGridRelative137d40n64.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_0_valid : cap_relativeHlawka330Band2Box0160_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_1_valid : cap_relativeHlawka330Band2Box0160_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_2_valid : cap_relativeHlawka330Band2Box0160_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_2) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_3_valid : cap_relativeHlawka330Band2Box0160_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_4_valid : cap_relativeHlawka330Band2Box0160_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_5_valid : cap_relativeHlawka330Band2Box0160_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0160_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0160_6_valid : cap_relativeHlawka330Band2Box0160_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0160_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0160 : ChartReplay 64 59 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n64 (by decide) (137/97:ℚ) 751693880891705876436135259348118087319441306363652115854723252942377038664697303141600680347206519329034301398879380552385248566151713421530514072317340528050636491739759814324592011755897646392114545581747621637647871697865643012603121580885505885343184148051447538886876034084205417571269538511283833323804283891073715163947428081396740552832294349791999038418003939166312074655069238415847051693699117748409142002541995913206230905115518536786143756853465125883042227282461111884882173148727366866150174890259738437862621331644048825037556954342624243072335902158738456550864632142918248095494301010621272239361892783910428396991119711344858558503100618110201235491153283836131817926220009008738301569484131080394974806207248880407483290054927976836262791881407946813381253171521906495008190415520055373761172932398658198298199540471256220719426743670276874825221997530857000589287667114645056592828637387145912129776936091100835476612519909184075707206832481785970782399096956689696361514883387846029036199735187012797028413080988991873096415315827997864746481337091415919768996818804382854748776807130600868488464534489209172213732903898080595282758247535315033926532101780856497666245424805819369985751187956006767213526414835508729395006125468625373336017444266128332200885263588176113837595883452867397836990795586188380429538670744073830391948080745250952922521349706553506159717038440359559130092865130021207657860350672444241145276614061309918796876603891281436461257639725990594169466719838860944362566156709312543 j.val
  caps := ![cap_relativeHlawka330Band2Box0160_0,cap_relativeHlawka330Band2Box0160_1,cap_relativeHlawka330Band2Box0160_2,cap_relativeHlawka330Band2Box0160_3,cap_relativeHlawka330Band2Box0160_4,cap_relativeHlawka330Band2Box0160_5,cap_relativeHlawka330Band2Box0160_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0160_0 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3832436711756353552001244188550737246503722709425087415837156848312989896036454257350983042008960952654124720810076941111837386786157892151724999834498371779685321155209699675556567217525971028238358131034608255021977662840724497163911536907276417 (-220703744337657141/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_1 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3831340813165537755390513452187680577697768919372820107923737904054770992166717478224117581723907404531052599170224618600448319998536547923863791335324960489867894979541682559589330095786124923996553162298269886171744249969482552983232835723776129 (-11032031474389077/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_2 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3816370677965889318819451181922074752988312898485016611241693936801805880073103232531242898601265989750734423685980206645838244190204711310871457346347078925950763121260867514169061283531178430005390804225477195259155963162933955313748634862968961 (-219778524734498811/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_3 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3832884224084367309091399832137986423642842166231293933459087456618577381690830213420630041294931033237414874578742586770554999256998225435183263484303557214180415192670083593104431630632534118157703421743258041577665855824057737919774334668697729 (-27591189121989783/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_4 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3819128943811139633432777451634791532407992184968902050526814572469082090696993543260581646418238404656235407395902293801068972921374888480920765502100554417044767523604683906280378082968515360680787256609963576817596925432234290363921793999319169 (-21993736711593027/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_5 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3832855181755880079200400180329845651815503295216042844395991718902088062826033377485034471180792353751882344097678114985523079869016347338984456041420975059641250951035756027094543445350997009031700680988769709878239414299696960096836759341404288 (-220727839879912197/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_6 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3832914672947148607837102912276158303045573612251598098530438838248338925632805488292934462926154801719300913278547833576033785641822277839887122352034496227039090327218715000231328829996830017190910838605043801101279507043510478218502074057294086 (-220731267936841077/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_7 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3828978356489513582960733961842365749284887678803407839173303578112899851801403623597464218830535331670271836055262281257945904721184893412551716435502933085126814652325377264607172083330784853866144788402611278672475849369660460146336458861904134 (-220504578659007687/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_8 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3831767644230036100664392255305932068718412869961632779855003105783571199985525251245149387835711939796479842555947699646449420295059735594187690359673093955542322432272212481416908104248389539560731566676984881542264759495932585426043926811705604 (-220665213618972999/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_9 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3832126805366813741413703628908083453722469942450667619278823855204120640038851676306734729037176834649914169726649680156858157046434020968416302976832227877564150936594670916195446787342523459107875755440302806878121990856461098189349558717247616 (-44137178895641157/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_10 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3833566809968070000466656356092177543147648566331650873573212078648059954803023895622990461027384487982318071391530041447822661202006757475036255050057854535487392348292347153378260050033749861290031353447926385412466937313477801219043193790071046 (-55192205185655523/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0160_11 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3831454534067935882034332512285588272520903139474458929251150490642934190268694414935725561110818412922133319335393216344297769927364193883481110062225270354955336974027885421206823930415616882670123062765519771913132396889808565843703516481650948 (-110323589539279077/25000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0160 : ChartTree 59 7 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0160_0)
          (.leaf leaf_relativeHlawka330Band2Box0160_1))
        (.leaf leaf_relativeHlawka330Band2Box0160_2))
      (.split 2 false
        (.leaf leaf_relativeHlawka330Band2Box0160_3)
        (.leaf leaf_relativeHlawka330Band2Box0160_4)))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0160_5)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0160_6)
            (.leaf leaf_relativeHlawka330Band2Box0160_7)))
        (.leaf leaf_relativeHlawka330Band2Box0160_8))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0160_9)
          (.leaf leaf_relativeHlawka330Band2Box0160_10))
        (.leaf leaf_relativeHlawka330Band2Box0160_11)))

private theorem support_relativeHlawka330Band2Box0160 : ∀ j, ((model_relativeHlawka330Band2Box0160.support j).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0160_0_valid : leaf_relativeHlawka330Band2Box0160_0.Valid model_relativeHlawka330Band2Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0160_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_1_valid : leaf_relativeHlawka330Band2Box0160_1.Valid model_relativeHlawka330Band2Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0160_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_2_valid : leaf_relativeHlawka330Band2Box0160_2.Valid model_relativeHlawka330Band2Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0160_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_3_valid : leaf_relativeHlawka330Band2Box0160_3.Valid model_relativeHlawka330Band2Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0160_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_4_valid : leaf_relativeHlawka330Band2Box0160_4.Valid model_relativeHlawka330Band2Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0160_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_5_valid : leaf_relativeHlawka330Band2Box0160_5.Valid model_relativeHlawka330Band2Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0160_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_6_valid : leaf_relativeHlawka330Band2Box0160_6.Valid model_relativeHlawka330Band2Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0160_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_7_valid : leaf_relativeHlawka330Band2Box0160_7.Valid model_relativeHlawka330Band2Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0160_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_8_valid : leaf_relativeHlawka330Band2Box0160_8.Valid model_relativeHlawka330Band2Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0160_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_9_valid : leaf_relativeHlawka330Band2Box0160_9.Valid model_relativeHlawka330Band2Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0160_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_10_valid : leaf_relativeHlawka330Band2Box0160_10.Valid model_relativeHlawka330Band2Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0160_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0160_11_valid : leaf_relativeHlawka330Band2Box0160_11.Valid model_relativeHlawka330Band2Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0160_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0160 : tree_relativeHlawka330Band2Box0160.Valid model_relativeHlawka330Band2Box0160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0160_0_valid,leaf_relativeHlawka330Band2Box0160_1_valid⟩,leaf_relativeHlawka330Band2Box0160_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0160_3_valid,leaf_relativeHlawka330Band2Box0160_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0160_5_valid,⟨leaf_relativeHlawka330Band2Box0160_6_valid,leaf_relativeHlawka330Band2Box0160_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0160_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0160_9_valid,leaf_relativeHlawka330Band2Box0160_10_valid⟩,leaf_relativeHlawka330Band2Box0160_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0160 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0160.orders model_relativeHlawka330Band2Box0160.signs := by
    simpa only [model_relativeHlawka330Band2Box0160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0160.orders model_relativeHlawka330Band2Box0160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0160.orders model_relativeHlawka330Band2Box0160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0160.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0160_0_valid
    · exact cap_relativeHlawka330Band2Box0160_1_valid
    · exact cap_relativeHlawka330Band2Box0160_2_valid
    · exact cap_relativeHlawka330Band2Box0160_3_valid
    · exact cap_relativeHlawka330Band2Box0160_4_valid
    · exact cap_relativeHlawka330Band2Box0160_5_valid
    · exact cap_relativeHlawka330Band2Box0160_6_valid
  have hExtra : model_relativeHlawka330Band2Box0160.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0160.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0160.signs i (model_relativeHlawka330Band2Box0160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0160 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n64,support_relativeHlawka330Band2Box0160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0160 valid_relativeHlawka330Band2Box0160
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0160 p ha hb X h he ht

#print axioms solution
