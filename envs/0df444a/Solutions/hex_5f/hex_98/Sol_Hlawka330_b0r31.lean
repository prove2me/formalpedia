-- Prove2me | solution 1 for Hlawka330.b0r31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:09:46.629492+00:00
-- url     : https://prove2.me/submissions/aee57066-935b-4011-a37a-00c5e63a1858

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

def gridExponentsRelative531d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224386715058, 10224386715061), (10450267204068, 10450267204071), (10677628551779, 10677628551782),
  (10906458146352, 10906458146355), (11136743667857, 11136743667860), (11368473077369, 11368473077372), (11601634606625, 11601634606628),
  (11836216748199, 11836216748202), (12072208246166, 12072208246169), (12309598087229, 12309598087232), (12548375492264, 12548375492267),
  (12788529908283, 12788529908286), (13030051000761, 13030051000764), (13272928646332, 13272928646335), (13517152925813, 13517152925816),
  (13762714117546, 13762714117549), (14009602691036, 14009602691039), (14257809300874, 14257809300877), (14507324780924, 14507324780927),
  (14758140138757, 14758140138760), (15010246550325, 15010246550328), (15263635354862, 15263635354865), (15518298049991, 15518298049994),
  (15774226287037, 15774226287040), (16031411866528, 16031411866531), (16289846733879, 16289846733882), (16549522975245, 16549522975248),
  (16810432813539, 16810432813542), (17072568604605, 17072568604608), (17335922833538, 17335922833541), (17600488111140, 17600488111143),
  (17866257170518, 17866257170521), (18133222863799, 18133222863802), (18401378158974, 18401378158977), (18670716136853, 18670716136856),
  (18941229988133, 18941229988136), (19212913010563, 19212913010566), (19485758606225, 19485758606228), (19759760278892, 19759760278895),
  (20034911631489, 20034911631492), (20311206363642, 20311206363645), (20588638269303, 20588638269306), (20867201234463, 20867201234466),
  (21146889234934, 21146889234937), (21427696334211, 21427696334214), (21709616681400, 21709616681403), (21992644509218, 21992644509221),
  (22276774132047, 22276774132050), (22561999944066, 22561999944069), (22848316417427, 22848316417430), (23135718100498, 23135718100501),
  (23424199616156, 23424199616159), (23713755660134, 23713755660137), (24004380999418, 24004380999421), (24296070470695, 24296070470698),
  (24588818978843, 24588818978846), (24882621495469, 24882621495472), (25177473057493, 25177473057496), (25473368765765, 25473368765768),
  (25770303783733, 25770303783736), (26068273336139, 26068273336142), (26367272707761, 26367272707764), (26667297242183, 26667297242186),
  (26968342340610, 26968342340613)
]

def supportGridRelative531d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative531d160n64[i.val]!⟩

theorem supportGridValidRelative531d160n64 : supportGridRelative531d160n64.Valid (531/371:ℚ) (531/371:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (53/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (581888969909/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1605186443587/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3081888969909/2500000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3081888969909/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(53/16:ℚ)) ⟨3081888969909, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13932742323223/10000000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13932742323223/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(53/16:ℚ)) ⟨13932742323223, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (53/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(70169279/58300000:ℚ),(258358449/116600000:ℚ),(22401/31250:ℚ),(581888969909/2500000000000:ℚ),(1605186443587/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0310_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_0_valid : cap_relativeHlawka330Band0Box0310_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_1_valid : cap_relativeHlawka330Band0Box0310_1.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_1) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(109603/5000000:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_2_valid : cap_relativeHlawka330Band0Box0310_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_2) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(304783/25000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_3_valid : cap_relativeHlawka330Band0Box0310_3.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_3) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(61507/25000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_4_valid : cap_relativeHlawka330Band0Box0310_4.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_4) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(1218269/100000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_5_valid : cap_relativeHlawka330Band0Box0310_5.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_5) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(304783/25000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_6_valid : cap_relativeHlawka330Band0Box0310_6.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_6) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(109603/5000000:ℚ),(1218269/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_7_valid : cap_relativeHlawka330Band0Box0310_7.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_7) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0310_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487847542969/2500000000000:ℚ),(2190509/100000000:ℚ),(2190509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0310_8_valid : cap_relativeHlawka330Band0Box0310_8.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0310_8) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0310 : ChartReplay 64 80 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n64 (by decide) (531/371:ℚ) 6587180436407482977642646738685727677868964553098979594889936829815010435583095019824184740120803101572347570718221918822170756967087952851656196324296045604080096156113456157661087104866049141623032679708267279666328514188808873069828461906916657669569801456196383296196241271770849404484842129306747942875915752953494537353116545591926389194875277018917438266357458991370891406576122465917563724048957022162891969125785959279112691202608820575697882304194041667244575581035511828015384247369720818566836051952621836012167200287110973448429453064480981991774241823710698214607508781140165258688694468712194311504333007474642388107115548164597982370399469743565772519294466749491217034555603154585610501026539990871210790719741818885285939476127431815205790760379500668218760902615021407892356696533940084641486105817510709026072102445186706033471905495866819377743818312848476066213392388043005940452598197398447130090415206219266341073441441708166002399569589302981003909079364934402596202598337150996189967088045984414410409081275864143643116368084186180585729468554690129750773055046015678186992822784190369043671598808464694487253223798727183806577789913350297789337715515188825977873375010120742875691659531866788686084770763301863784957992579069577433501316831589106559973654372497954716108150480422102543397754996309145861023625051546926214910851470103721157042875608982531900690224834972416304712442258054451707751522758362693908730595422630490935811233770366702892153863016652159008512281339507665842514446191277993752953013038985880325784012473369254498150782634693707095063779008801630302641800464678611112124945912249222404635665699136832756830568233276330063372601777068435502911595159940196533510237873681269470688829786659318335471939147306665703065814717351263532637883673831890105885371653570974429037628298410158983942631423179190532495936841908112181049612999654854127680574165822561058249803216451091946229997384311793955527984737600566198317708387709008453635507980680808934306820900305628857482131289589068401864066389195932375943915620408589861290 j.val
  caps := ![cap_relativeHlawka330Band0Box0310_0,cap_relativeHlawka330Band0Box0310_1,cap_relativeHlawka330Band0Box0310_2,cap_relativeHlawka330Band0Box0310_3,cap_relativeHlawka330Band0Box0310_4,cap_relativeHlawka330Band0Box0310_5,cap_relativeHlawka330Band0Box0310_6,cap_relativeHlawka330Band0Box0310_7,cap_relativeHlawka330Band0Box0310_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0310_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3664021420972400918562003652430189314893391146400157311299881899354538903931051989248834658404914563973512277663520461600529858322126000952517210307799293385239640901631053756946832820838476302006284061489508680535782124327236450158177111930802432 (-1230159039040842884392833/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3663033643193737229630089879678515214139378199715255473944783693582407894805422390519776105300436044590593886785237574121818882232152266767655643429971478059898494259701288770774282083588533179960631681136092126135278708449088328081515653373517952 (-614913697340986510391307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3662324489440027679495767869171122156284620369385263429238481686068935993692788582314326337604167191349403673819068071976713462914694375629602430297110769818863053641088767679028470729885016137045136913959596051757105920011930071807493290982609155 (-49183573065067399381209/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3653426466977182398646721315155527852061696174567929757710142964481970083375277883162787990331020907447721296359539706846711534450120221336045799689294017161824806262563424204978065399248022934554048248665280538643698755049970021841509073397104770 (-613300950101312834347611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3665028681855736470337514526838897904821660835287943983648133856779104840068721409159149289006802768989339569366852696290551130950850763448354732921479874641622843224169690740526376167999919175894258571249756476488901064012766111715909459576590598 (-307624308234969993000777/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3665198872505363649823199928661545278117955030135932053729384772651657429644791109538062360336151912688188620693399903926946645439207330303663531385716651227131765539066003523593954796117542819084232687909462060828170732599331349418069364144574723 (-1230554373270313307135003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3663835393788496760681557899675018243311374095539266209425424475914874857585485805486949073396648992510084349113944313592004666079156892121002986888386223332997877798708828715574651554912389119812244294263433189399612489928641559672934170510987523 (-1230096569949027749085003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3664428247993600922686605498314279258075235322272452038078491341348540105219071112870476475691666919663436473479511673225359458350634350518151327319450488912799206903540328183066925535194835730060133397384379770470262655868770018548956900213625091 (-246059121641027077875291/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3663050417417544584773374985103373565713526022453121857173313126510775896788650185709835261889713848547986780517416732768639763842592856349721874689526588710003821565541200710039148082298910244022919658558456204315155426262020250846608681932656899 (-122983304610793017610377/29150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3665264667054025090022489917551918706432365816465960603066017649684429873525729314329244627648252042716000256990039014636967513727886332336031422011662837388142989817181574703208216658107103733723282577910835714991868132074805200448812148576764034 (-1230576443202746831467833/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3664569969347231148754043899244951582332373173294110689553678573223599249718255370853749201962667753107830053389275268026795268336639653787315562817084419608751886512829877527702598980962352399419658582331029777835019407127575056707475184881471744 (-615171619220605095647557/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3662896089349127712909511056032638902658424579438503288950917963697823077828127271093313267797280077442767823924357727846447115808232027901411602247788316568266039741748225000030093882275779894856238164995905992260817298608973487193206927310323840 (-24595624168859513811/5830000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3665130264888112402458223894748521963962837516254778235440172346883055280232202650986588649120969386491389370402605782750920510810473637189053703066924127811503595280245181049050334140334406076144532943768247222991994564297847588866709425165144323 (-615265682577731720468283/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0310_13 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3665070382992874114624266423321458752174159177888431396180397372827412848796763925230277066775393005294282045396823402300722502355742612226343255417409499065023997655577112439434889881544644597575771260319824068879695199801241086679022081285156994 (-1230511221152994887760111/291500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0310 : ChartTree 80 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0310_0)
            (.leaf leaf_relativeHlawka330Band0Box0310_1))
          (.leaf leaf_relativeHlawka330Band0Box0310_2))
        (.leaf leaf_relativeHlawka330Band0Box0310_3))
      (.leaf leaf_relativeHlawka330Band0Box0310_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0310_5)
            (.leaf leaf_relativeHlawka330Band0Box0310_6))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0310_7)
            (.leaf leaf_relativeHlawka330Band0Box0310_8)))
        (.leaf leaf_relativeHlawka330Band0Box0310_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0310_10)
            (.leaf leaf_relativeHlawka330Band0Box0310_11))
          (.leaf leaf_relativeHlawka330Band0Box0310_12))
        (.leaf leaf_relativeHlawka330Band0Box0310_13)))

private def supportIndex_relativeHlawka330Band0Box0310 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0310_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0310.support (supportIndex_relativeHlawka330Band0Box0310 0 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0310_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band0Box0310.support (supportIndex_relativeHlawka330Band0Box0310 64 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0310 : ∀ j, ((model_relativeHlawka330Band0Box0310.support j).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0310 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0310_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0310 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0310_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0310_0_valid : leaf_relativeHlawka330Band0Box0310_0.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0310_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_1_valid : leaf_relativeHlawka330Band0Box0310_1.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0310_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_2_valid : leaf_relativeHlawka330Band0Box0310_2.Valid model_relativeHlawka330Band0Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0310_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_3_valid : leaf_relativeHlawka330Band0Box0310_3.Valid model_relativeHlawka330Band0Box0310 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0310_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_4_valid : leaf_relativeHlawka330Band0Box0310_4.Valid model_relativeHlawka330Band0Box0310 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0310_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_5_valid : leaf_relativeHlawka330Band0Box0310_5.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0310_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_6_valid : leaf_relativeHlawka330Band0Box0310_6.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0310_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_7_valid : leaf_relativeHlawka330Band0Box0310_7.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0310_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_8_valid : leaf_relativeHlawka330Band0Box0310_8.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0310_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_9_valid : leaf_relativeHlawka330Band0Box0310_9.Valid model_relativeHlawka330Band0Box0310 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0310_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_10_valid : leaf_relativeHlawka330Band0Box0310_10.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0310_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_11_valid : leaf_relativeHlawka330Band0Box0310_11.Valid model_relativeHlawka330Band0Box0310 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0310_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_12_valid : leaf_relativeHlawka330Band0Box0310_12.Valid model_relativeHlawka330Band0Box0310 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0310_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0310_13_valid : leaf_relativeHlawka330Band0Box0310_13.Valid model_relativeHlawka330Band0Box0310 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0310) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0310_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0310 : tree_relativeHlawka330Band0Box0310.Valid model_relativeHlawka330Band0Box0310 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0310_0_valid,leaf_relativeHlawka330Band0Box0310_1_valid⟩,leaf_relativeHlawka330Band0Box0310_2_valid⟩,leaf_relativeHlawka330Band0Box0310_3_valid⟩,leaf_relativeHlawka330Band0Box0310_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0310_5_valid,leaf_relativeHlawka330Band0Box0310_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0310_7_valid,leaf_relativeHlawka330Band0Box0310_8_valid⟩⟩,leaf_relativeHlawka330Band0Box0310_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0310_10_valid,leaf_relativeHlawka330Band0Box0310_11_valid⟩,leaf_relativeHlawka330Band0Box0310_12_valid⟩,leaf_relativeHlawka330Band0Box0310_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0310 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0310.orders model_relativeHlawka330Band0Box0310.signs := by
    simpa only [model_relativeHlawka330Band0Box0310,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0310.orders model_relativeHlawka330Band0Box0310.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0310.orders model_relativeHlawka330Band0Box0310.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0310.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0310_0_valid
    · exact cap_relativeHlawka330Band0Box0310_1_valid
    · exact cap_relativeHlawka330Band0Box0310_2_valid
    · exact cap_relativeHlawka330Band0Box0310_3_valid
    · exact cap_relativeHlawka330Band0Box0310_4_valid
    · exact cap_relativeHlawka330Band0Box0310_5_valid
    · exact cap_relativeHlawka330Band0Box0310_6_valid
    · exact cap_relativeHlawka330Band0Box0310_7_valid
    · exact cap_relativeHlawka330Band0Box0310_8_valid
  have hExtra : model_relativeHlawka330Band0Box0310.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0310.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0310,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0310.signs i (model_relativeHlawka330Band0Box0310.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0310 p (53/16 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n64,support_relativeHlawka330Band0Box0310,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0310 valid_relativeHlawka330Band0Box0310
private def model_relativeHlawka330Band0Box0311 : ChartReplay 64 105 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n64 (by decide) (531/371:ℚ) 1125510622769827000045082607634293797995523312972447028549564411690899001053463196753770159626964396945654273632774243669728515328590059749910472211532690012863142401522085915007186633754661219683675162881662016767758435314616445500479898736839274819000684332976987803279112579368278941678002349088028850489874865861260180554429364996948136023475672812739565126860471681120569654190818350709805283404522464340433988466573467480898350644661835042623470554400558435940732291330137115768794885533388068200549948365042504694510102525318243989494918417633868382231161441586139652509083804103382355675280231731564548234304992991518060572183521314558410175714381156798821335078158343624345054874061305816433279548788447607831882472395640152941011728548409097481615718780905511901770365128324358584098215701655575260348452839314577404716067268340234408300357680755017156056738626915545311465141759453330050802172082459743563995368103403270616292130614800237332317914049485054405875865027221138701711780747183574543152593050078287238865313337230803024584080540507358652652928813945933337372709152123956626351222681871335898782278180483082693041871627679057689116939497322303303222018692599237989648629461328075058124898087457886746694106188946217580803129959730606387155302043688464143156079177875601462574598580237398751151050673761476256478837679942696945468609348564817185877488032004623981770983269823649206153211945679429927830947078604261114830008085060294085857251363334635568343517415097447255328702083113394664406553092010091968304788853137751445282078600000872253844947300959293529927376440427086732032210959500058318368542616010657964711200959016746182769183465617685008788968292416255795729273691149059636170819050891936264693796643676173409678057449373410485853960692108095912574197181649203255601736669177043926909106330699571036457712677357696821613801282417724484114379159319137913288043156899242770985282225825883032994364232271437474121133060382998881510609776835748209878913485077218961326587928588655237065529079327718165527552451023970939097145755189998165012827499384308019029227332152370054802844295915225784355084863850909485243827136807591129148760721165204749846553709343889968169454424176627523185323622222452578381733010187443901856071094645182880699827401083687963675819434864949270952030899556490207625085606550812542824875246939281689917302345097759409290200805135623471164358503909781341934070887621360792413823756722380903081759920161682528543798143316870326794727925104058026940357593708475854306278030769615574820552952439872676589403086417151091851037567065399381279134673897249414344444468027412620767535036929545257223841226801087575448592977985074017026799165376812712119617526724448067787 j.val
  caps := ![cap_relativeHlawka330Band0Box0310_0,cap_relativeHlawka330Band0Box0310_1,cap_relativeHlawka330Band0Box0310_2,cap_relativeHlawka330Band0Box0310_3,cap_relativeHlawka330Band0Box0310_8,cap_relativeHlawka330Band0Box0310_5,cap_relativeHlawka330Band0Box0310_6,cap_relativeHlawka330Band0Box0310_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0311_0 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3665130785826739948554467973425802266011569801488407161167071830582379428293559583642029058436617133705644206664944789251254194092572142128560632510800434787168536086703837488602924115431341848382461041982028436718388352185191826024748195296547072 (-615265745846637930822611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_1 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3664869248588769636449368224845827111895700093766262781421030424059542692928582308173245559373567959370256961869234590493109359986865902583022405099178298892839068069976679364179901575262055407483997942492593731375722615162470127299128089485291648 (-615221838891245636597611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_2 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3665041679274495077120197472874202982172560035421792204795813258012668426514671416013696929524322784598715755354557761730816333567928343494621067647539828379028190333065821464211447331976866652718330496989272857585860258006555137853135295491576064 (-49220064051021469435209/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_3 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3664799208390292951942508181001473331428878397255205828890209158746818449902728775450796030710960999530685694476626303597019860934070206315420832913870321650736257557203493140145862508661581485007784116776476892393942165537349933373463587541192962 (-1230420158202127072867617/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_4 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3664995341783572809566043352830987068380345881372939253536906283081439485826573185773454976684479520301923689355747290761958376479509109557857728505240969376476546355057316984132748297998777437421312647550372978114641776081341987854481396034932995 (-615243011002794412316307/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_5 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3664991721260111073942399940952679371668865719420666954937931276811019590860853482125593980941414004143623169385012072941713027118796175449164347109845536306089777354770698008822736047392164740644404379213709145880647708920374143843715337410547971 (-1230484798576737220747611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_6 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3663585108824880964007638621778494386082889914043980660006667605537394740537862498381552252794435817706449724049293390051281378675349638185367116933274422421030093225089423400296953494744220607126981497074675317502107045046787444890027538275078400 (-24600250961123061243/5830000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_7 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3663506655467569493733839876646473552624212500280992869853619805632724615358798020405768159965247404357686076392951240440257986350212415500975108614513060772323359404967551511144244748113238052339740541324096807415479000697053888076009650969088258 (-245997241788220614535291/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_8 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3663627669510753394759501691198958000978433156095488161891014858287637503102642599049848730068607581826392426367739846920148976292115492293458559357015495274124093887555253197358151661820080206027729545552514121902462974819106353847623729539158272 (-615013434808059920880729/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_9 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3663781632922131363840296646214860573444795901025137176576635211083404231534220261798891188203986382001959963481306763528360411437057520098953809724440005293568685827283495057245857862836612847465085859848118494230012237226452889185269030012031234 (-24601570283453047627977/5830000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_10 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3661703999440730280634504995243632803008379972035862912111694271883404901974014626191142648498183076634181511726935474608051765433493376201271027975511071835633298311070445806252008570876764731643011823865983095889050594605208922311702129732014210 (-122938097749351131656083/29150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_11 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3664460259672265055682186697817322476322821231278592353769824191824344349816649171106213222138926483051295809794304242549120490359091107441238885531771947549009838156478047628903306265568831477361680637812678840855997613425200169782612286027043078 (-1230306382879735267286781/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_12 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3665125133642630934521643095821347455612595339042341796680349600939214729715576642914096833749862773769484899657959157489227534728192198035839815404271818579920744743040975039152234436112708274161406791973573640467872541836541545670163830067663107 (-615264793782525726878861/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0311_13 : ReplayLeaf 105 8 := (decodeReplayLeaf 16 3661639064440804328559487897216660201957780460075473601336606047205407548105276931667029125536213133785067277236086690129442351946672710885136524361161283325476875973476571392204459600918376092822372792862122825433751986006174854392717389554581634 (-1229359197002493006639889/291500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0311 : ChartTree 105 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0311_0)
            (.leaf leaf_relativeHlawka330Band0Box0311_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0311_2)
            (.leaf leaf_relativeHlawka330Band0Box0311_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0311_4)
            (.leaf leaf_relativeHlawka330Band0Box0311_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0311_6)
              (.leaf leaf_relativeHlawka330Band0Box0311_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0311_8)
              (.leaf leaf_relativeHlawka330Band0Box0311_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0311_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0311_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0311_12)
        (.leaf leaf_relativeHlawka330Band0Box0311_13)))

private def supportIndex_relativeHlawka330Band0Box0311 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0311_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0311.support (supportIndex_relativeHlawka330Band0Box0311 0 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0311_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band0Box0311.support (supportIndex_relativeHlawka330Band0Box0311 64 (by decide) j)).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0311 : ∀ j, ((model_relativeHlawka330Band0Box0311.support j).witness).Valid supportGridRelative531d160n64 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0311 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0311_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0311 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0311_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0311_0_valid : leaf_relativeHlawka330Band0Box0311_0.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0311_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_1_valid : leaf_relativeHlawka330Band0Box0311_1.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0311_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_2_valid : leaf_relativeHlawka330Band0Box0311_2.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0311_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_3_valid : leaf_relativeHlawka330Band0Box0311_3.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0311_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_4_valid : leaf_relativeHlawka330Band0Box0311_4.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0311_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_5_valid : leaf_relativeHlawka330Band0Box0311_5.Valid model_relativeHlawka330Band0Box0311 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0311_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_6_valid : leaf_relativeHlawka330Band0Box0311_6.Valid model_relativeHlawka330Band0Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0311_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_7_valid : leaf_relativeHlawka330Band0Box0311_7.Valid model_relativeHlawka330Band0Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0311_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_8_valid : leaf_relativeHlawka330Band0Box0311_8.Valid model_relativeHlawka330Band0Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0311_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_9_valid : leaf_relativeHlawka330Band0Box0311_9.Valid model_relativeHlawka330Band0Box0311 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0311_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_10_valid : leaf_relativeHlawka330Band0Box0311_10.Valid model_relativeHlawka330Band0Box0311 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0311_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_11_valid : leaf_relativeHlawka330Band0Box0311_11.Valid model_relativeHlawka330Band0Box0311 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0311_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_12_valid : leaf_relativeHlawka330Band0Box0311_12.Valid model_relativeHlawka330Band0Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0311_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0311_13_valid : leaf_relativeHlawka330Band0Box0311_13.Valid model_relativeHlawka330Band0Box0311 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0311) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0311_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0311 : tree_relativeHlawka330Band0Box0311.Valid model_relativeHlawka330Band0Box0311 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0311_0_valid,leaf_relativeHlawka330Band0Box0311_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0311_2_valid,leaf_relativeHlawka330Band0Box0311_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0311_4_valid,leaf_relativeHlawka330Band0Box0311_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0311_6_valid,leaf_relativeHlawka330Band0Box0311_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0311_8_valid,leaf_relativeHlawka330Band0Box0311_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0311_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0311_11_valid,⟨leaf_relativeHlawka330Band0Box0311_12_valid,leaf_relativeHlawka330Band0Box0311_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0311 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0311.orders model_relativeHlawka330Band0Box0311.signs := by
    simpa only [model_relativeHlawka330Band0Box0311,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0311.orders model_relativeHlawka330Band0Box0311.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0311.orders model_relativeHlawka330Band0Box0311.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0311.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0310_0_valid
    · exact cap_relativeHlawka330Band0Box0310_1_valid
    · exact cap_relativeHlawka330Band0Box0310_2_valid
    · exact cap_relativeHlawka330Band0Box0310_3_valid
    · exact cap_relativeHlawka330Band0Box0310_8_valid
    · exact cap_relativeHlawka330Band0Box0310_5_valid
    · exact cap_relativeHlawka330Band0Box0310_6_valid
    · exact cap_relativeHlawka330Band0Box0310_7_valid
  have hExtra : model_relativeHlawka330Band0Box0311.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0311.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0311,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0311.signs i (model_relativeHlawka330Band0Box0311.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0311 p (53/16 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n64,support_relativeHlawka330Band0Box0311,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0311 valid_relativeHlawka330Band0Box0311
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (53/16 : ℝ)≤p) (hb : p≤(531/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0310 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0311 p ha hb X h he ht

#print axioms solution
