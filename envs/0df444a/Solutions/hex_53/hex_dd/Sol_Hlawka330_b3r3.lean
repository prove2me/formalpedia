-- Prove2me | solution 1 for Hlawka330.b3r3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:46:53.957906+00:00
-- url     : https://prove2.me/submissions/e2d41bb3-f8fc-4adc-9c9c-437a49862f4e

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

def gridExponentsRelative553d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220560396016, 10220560396019), (10442506641628, 10442506641631), (10665826248362, 10665826248365),
  (10890507025590, 10890507025593), (11116537069136, 11116537069139), (11343904750479, 11343904750482), (11572598706505, 11572598706508),
  (11802607829794, 11802607829797), (12033921259379, 12033921259382), (12266528371968, 12266528371971), (12500418773591, 12500418773594),
  (12735582291650, 12735582291653), (12972008967348, 12972008967351), (13209689048465, 13209689048468), (13448612982474, 13448612982477),
  (13688771409971, 13688771409974), (13930155158395, 13930155158398), (14172755236035, 14172755236038), (14416562826296, 14416562826299),
  (14661569282212, 14661569282215), (14907766121200, 14907766121203), (15155145020029, 15155145020032), (15403697810009, 15403697810012),
  (15653416472368, 15653416472371), (15904293133830, 15904293133833), (16156320062361, 16156320062364), (16409489663093, 16409489663096),
  (16663794474407, 16663794474410), (16919227164166, 16919227164169), (17175780526102, 17175780526105), (17433447476329, 17433447476332),
  (17692221050003, 17692221050006), (17952094398093, 17952094398096), (18213060784284, 18213060784287), (18475113581983, 18475113581986),
  (18738246271445, 18738246271448), (19002452436992, 19002452436995), (19267725764338, 19267725764341), (19534060038004, 19534060038007),
  (19801449138831, 19801449138834), (20069887041568, 20069887041571), (20339367812549, 20339367812552), (20609885607451, 20609885607454),
  (20881434669125, 20881434669128), (21154009325495, 21154009325498), (21427603987534, 21427603987537), (21702213147302, 21702213147305),
  (21977831376047, 21977831376050), (22254453322369, 22254453322372), (22532073710441, 22532073710444), (22810687338291, 22810687338294),
  (23090289076128, 23090289076131), (23370873864728, 23370873864731), (23652436713869, 23652436713872), (23934972700810, 23934972700813),
  (24218476968819, 24218476968822), (24502944725744, 24502944725747), (24788371242626, 24788371242629), (25074751852355, 25074751852358),
  (25362081948364, 25362081948367), (25650356983358, 25650356983361), (25939572468087, 25939572468090), (26229723970146, 26229723970149),
  (26520807112814, 26520807112817)
]

def supportGridRelative553d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative553d160n64[i.val]!⟩

theorem supportGridValidRelative553d160n64 : supportGridRelative553d160n64.Valid (553/393:ℚ) (553/393:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0030_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_0_valid : cap_relativeHlawka330Band3Box0030_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_1_valid : cap_relativeHlawka330Band3Box0030_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_2_valid : cap_relativeHlawka330Band3Box0030_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_3_valid : cap_relativeHlawka330Band3Box0030_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_4_valid : cap_relativeHlawka330Band3Box0030_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_5_valid : cap_relativeHlawka330Band3Box0030_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_6_valid : cap_relativeHlawka330Band3Box0030_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_7_valid : cap_relativeHlawka330Band3Box0030_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_7) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0030_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0030_8_valid : cap_relativeHlawka330Band3Box0030_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0030_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0030 : ChartReplay 64 129 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative553d160n64 (by decide) (553/393:ℚ) 2391997534224223461057026130175294465066868574529915387602732156587427475850486736102413690747886551413399672494767428790375026695431205989415860114267264287545137055012478165389890049562388234261984005474735995717292921541974074766935560093670535394688226294650418487218362310555698297359880058803781527631325535161892877880576996850246900822565476743452022175822007148644455811559118489612776557308632161429521321524697004410975810164950843108816872007166030682739284119823819066339628408405038225654118318909553097680380048645777910165273201081564009402171372929056172962568991538875452587526365087948440387965924493930209858971928493276531977460800897852097556548486360704175232367615856296030088228394369682717562484518252544628396483119979019727393805566801822362493710190706233137639341034486483361983908797406464656761827070343831749720366505973526491246845159881545130586347447321112315796553615282216687612754885315584435705267039063204242084726339598392693818617583984516441708464715088361274393750758880581262453679920607687457921868469660144628102674026556078092131004151990107932669914691797832965126038346418397124453959617306486419146939698983773594825676925594561635589087340406236125300205002997195716485672583316435755980242110201559646709416994042644143040140365751596064822624936456114520668624582471133509202297348359051637871937080999904017399511796145465768424631085497361749578311286813557399043045866390534010330029309579554751268651225833651173635488385891561589383603248943054991077602306579042975869419029348442222111838025274925364355174390933529702157729845648093947579291045431478362714667684247148087854217429229516619848452397168541331735443834060058029511029553936751664838713066417465384505940621778629305275902066584431900548658009936721125927121331040053141008699928657945618672475910567671933713713363037100924343332411568165784140519122614193911624998925229292911999668869184045014988782721693749104199884654033423219921593761190947346580544962664658984228318067015300611048525020129436316815116954787029369266869750723503172422497042665412417004105409089926948051938255649475018523644444760361366170323510996739945554562423943328931705917867233401496050178252044974562360418780923470006523567775564649449631238621783423597502722521118181600267120185580443683756919890806233583948385340132298547386123124172078460677638510187552542532235917366362076486329196006912127684276302329214045169137926774477905103182243959148880865233442520274995262886225953531606633410525401644538071078456219804411498944278729802404235374195283877444999768306288246691994828445262777503704831262600771311076092037418119856348008385724409572336357390702059559603846077989357090147431852418451097814702276101964710247695137229794958188110197312720307726717772972974988792682358491615578448248217617730716093076063126580521278395617686707387470404855436541974194684546433096979762981691674606275823809065508838880379473201421229394887268414030366508892656142336214236410919931475822600837219972709096227022481098763951383229585704075885616807568410068640863689741807210936486432642562804772624167636827654397802960850329765708861318052878005766278583486175947014854683594322849404936565779376440966849982547924036945603225339157090157556902416958381141451357513661224315367287177546699116476598232808282875926046183102948122 j.val
  caps := ![cap_relativeHlawka330Band3Box0030_0,cap_relativeHlawka330Band3Box0030_1,cap_relativeHlawka330Band3Box0030_2,cap_relativeHlawka330Band3Box0030_3,cap_relativeHlawka330Band3Box0030_4,cap_relativeHlawka330Band3Box0030_5,cap_relativeHlawka330Band3Box0030_6,cap_relativeHlawka330Band3Box0030_7,cap_relativeHlawka330Band3Box0030_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0030_0 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930393672674271921051494931459749073401704222248329445031175590286863800051328810263872049131947329641892433299962203891026549062935770287636474774681607353088610909516821076188987645531109816344122712244833309405408145687485361292056776936489216 (-565862306949389389/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_1 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930427247168818105176429967757001860051542826419431100383736249244656284833598575676767083889027209744441565461946093932322675460097461818416952256106286835051972354001616046057735864083639510539562429194868219082490188113626028014255262751752448 (-17683347998997249/3906250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_2 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3916242218574778754456792717797300784645463030724606542445279785594927225104097560951977791980089980488493983597380300929801644320975728992411298293408451558202709192780298615229315017697208226671410001828180174094255433112151984628329073676275842 (-140956224632605171/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_3 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3928992998939395959435434259609233720246157253583416246098258783618613805367916740897403639946327679341385325399929332097080722794450406802779347267733753999645872792757081832314752667507383592132645705138435952699081874134235855222175091819249925 (-2262642596741515847/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_4 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929983511645855325714752171169039412512302625694969331535474741601274003747418816567147001053794041590340017668618129950286953806070276667126088742035359533548846893919461550413326385908966454054426233166525453368799591887618569733122720852312321 (-17681352048317513/3906250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_5 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929297148957102303577896366258284895183411503996062524206863273121984484857453781618900276525367298618436159491165587029310524786727378033566733360582987338595900909595726199422193263366743458104037796992288033684247485850023690534228310402539648 (-1131408858786053157/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_6 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930519557493623618115807378374365800801950800814456637715937472305154589234337266302757895120682056635054215931974605569422457842223569892698038837675397926928671718425200807651855464571711586715275848747630996101212322345367914670795933956931841 (-1131760859756546957/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_7 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929963611790282199295060626183580830901910379091599607005740966962955141186889132531573153227009478870191032680326973105340339428739964938637126340612544561972013452873163148877242517928580482712290192985955813205936985355702578684407632737243264 (-1131600764861127729/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_8 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929132636538515755219592142393776748303534592461284718001459341871375703007127965113854234400353039105962917101919627235408614707929431830697245042230977612377164323716616007992899061610850450038360766650689321454305488775340731311269328414802177 (-2262723032037733959/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_9 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3928866645275278980947437098839626875739272126427630174803535643561692268365319928299520757605953928977601536769701507555457957860361961756608304653027411230264920576798712310913119297125302339329937775176217798272216212407485341948759732896899200 (-452513963973757169/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_10 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929636332097511818026919187758441724971777206624931198350249147480672995009330457925291535738124733210318388782598974918864099967228750635432132510388739157317752141912165586870106380460982099478081035382604573865736354033164406100867946822729985 (-2263013106699423873/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_11 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929515005491151353172789683747258782462551108674921192299746870095711415382351720304963875855075358640215912265322005248238549498110447372819399704445140809017283674612997545418370558413120559669509951396741099342456184654353485654764798509809923 (-11314716005598201/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_12 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930417531663414403287622510191665195730264355804344711447163420415689309641489011659228022641465677158515006015457369764200003847468802460131254347264474809693434503925407495479511603190049168862886553466633313331352158644921767296365060595347586 (-1131731466547423589/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_13 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3928657358181653477309758652575505371094183173259230821260504601229028193576991092367681368331723398100484971347643630203654387894256747005285191398862211065397170493509739765644610791655584071810855807789064185873282916102708932594355156995244288 (-565612332031386709/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_14 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3929341897585210117754375483153837064874632595787580671239173883947441220493512516599127523818596323996022052318224740011517230586147441632274244878013577245027287511975305463134774505724406314068240202125188498090651860985963727850796265977643264 (-2262843549797997027/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_15 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930262265905467862764563417095805273146764709618839141953600432820886499215731619130796410867214349618692381162826608497523126027852268062216167681287609173616118251444517614939709459313857520481957771346613474437489634664460680185434700067602688 (-2263373509559510741/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0030_16 : ReplayLeaf 129 9 := (decodeReplayLeaf 16 3930533362367253787768297060340817144942660539002614230772413347061424628394832534565373936823563532485852939520213120022145307151160388081566826693107664733881388561448435701752550048653744174124832255111714171826407796166236017575424833389904002 (-1131764811702667739/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0030 : ChartTree 129 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0030_0)
          (.leaf leaf_relativeHlawka330Band3Box0030_1))
        (.leaf leaf_relativeHlawka330Band3Box0030_2))
      (.leaf leaf_relativeHlawka330Band3Box0030_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0030_4)
              (.leaf leaf_relativeHlawka330Band3Box0030_5))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0030_6)
              (.leaf leaf_relativeHlawka330Band3Box0030_7)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0030_8)
              (.leaf leaf_relativeHlawka330Band3Box0030_9))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0030_10)
              (.leaf leaf_relativeHlawka330Band3Box0030_11))))
        (.leaf leaf_relativeHlawka330Band3Box0030_12))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0030_13)
            (.leaf leaf_relativeHlawka330Band3Box0030_14))
          (.leaf leaf_relativeHlawka330Band3Box0030_15))
        (.leaf leaf_relativeHlawka330Band3Box0030_16)))

private def supportIndex_relativeHlawka330Band3Box0030 {n : ℕ} (start : ℕ) (h : start+n≤129)
    (j : Fin n) : Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0030_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0030.support (supportIndex_relativeHlawka330Band3Box0030 0 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0030_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0030.support (supportIndex_relativeHlawka330Band3Box0030 64 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0030_through129 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0030.support (supportIndex_relativeHlawka330Band3Box0030 128 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0030 : ∀ j, ((model_relativeHlawka330Band3Box0030.support j).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0030 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0030_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0030 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0030_through128 a
    rwa [hEq] at hValid
  by_cases ht129 : j.val<129
  · let a : Fin 1 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0030 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0030_through129 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0030_0_valid : leaf_relativeHlawka330Band3Box0030_0.Valid model_relativeHlawka330Band3Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0030_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_1_valid : leaf_relativeHlawka330Band3Box0030_1.Valid model_relativeHlawka330Band3Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0030_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_2_valid : leaf_relativeHlawka330Band3Box0030_2.Valid model_relativeHlawka330Band3Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0030_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_3_valid : leaf_relativeHlawka330Band3Box0030_3.Valid model_relativeHlawka330Band3Box0030 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0030_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_4_valid : leaf_relativeHlawka330Band3Box0030_4.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0030_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_5_valid : leaf_relativeHlawka330Band3Box0030_5.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0030_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_6_valid : leaf_relativeHlawka330Band3Box0030_6.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0030_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_7_valid : leaf_relativeHlawka330Band3Box0030_7.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0030_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_8_valid : leaf_relativeHlawka330Band3Box0030_8.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0030_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_9_valid : leaf_relativeHlawka330Band3Box0030_9.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0030_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_10_valid : leaf_relativeHlawka330Band3Box0030_10.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0030_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_11_valid : leaf_relativeHlawka330Band3Box0030_11.Valid model_relativeHlawka330Band3Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0030_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_12_valid : leaf_relativeHlawka330Band3Box0030_12.Valid model_relativeHlawka330Band3Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0030_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_13_valid : leaf_relativeHlawka330Band3Box0030_13.Valid model_relativeHlawka330Band3Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0030_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_14_valid : leaf_relativeHlawka330Band3Box0030_14.Valid model_relativeHlawka330Band3Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0030_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_15_valid : leaf_relativeHlawka330Band3Box0030_15.Valid model_relativeHlawka330Band3Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0030_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0030_16_valid : leaf_relativeHlawka330Band3Box0030_16.Valid model_relativeHlawka330Band3Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0030_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0030 : tree_relativeHlawka330Band3Box0030.Valid model_relativeHlawka330Band3Box0030 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0030_0_valid,leaf_relativeHlawka330Band3Box0030_1_valid⟩,leaf_relativeHlawka330Band3Box0030_2_valid⟩,leaf_relativeHlawka330Band3Box0030_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0030_4_valid,leaf_relativeHlawka330Band3Box0030_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0030_6_valid,leaf_relativeHlawka330Band3Box0030_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0030_8_valid,leaf_relativeHlawka330Band3Box0030_9_valid⟩,⟨leaf_relativeHlawka330Band3Box0030_10_valid,leaf_relativeHlawka330Band3Box0030_11_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0030_12_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0030_13_valid,leaf_relativeHlawka330Band3Box0030_14_valid⟩,leaf_relativeHlawka330Band3Box0030_15_valid⟩,leaf_relativeHlawka330Band3Box0030_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0030 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(553/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0030.orders model_relativeHlawka330Band3Box0030.signs := by
    simpa only [model_relativeHlawka330Band3Box0030,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0030.orders model_relativeHlawka330Band3Box0030.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0030.orders model_relativeHlawka330Band3Box0030.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0030.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0030_0_valid
    · exact cap_relativeHlawka330Band3Box0030_1_valid
    · exact cap_relativeHlawka330Band3Box0030_2_valid
    · exact cap_relativeHlawka330Band3Box0030_3_valid
    · exact cap_relativeHlawka330Band3Box0030_4_valid
    · exact cap_relativeHlawka330Band3Box0030_5_valid
    · exact cap_relativeHlawka330Band3Box0030_6_valid
    · exact cap_relativeHlawka330Band3Box0030_7_valid
    · exact cap_relativeHlawka330Band3Box0030_8_valid
  have hExtra : model_relativeHlawka330Band3Box0030.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0030.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0030,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0030.signs i (model_relativeHlawka330Band3Box0030.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0030 p (69/20 : ℝ) (553/160:ℚ) (553/393:ℚ) supportGridRelative553d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative553d160n64,support_relativeHlawka330Band3Box0030,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0030 valid_relativeHlawka330Band3Box0030
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(553/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0030 p ha hb X h he ht

#print axioms solution
