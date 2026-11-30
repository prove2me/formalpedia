-- Prove2me | solution 1 for Hlawka330.b1r75
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:36:26.888246+00:00
-- url     : https://prove2.me/submissions/ac2f704a-d1cf-4215-b9a6-f8de285f1c73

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

def gridExponentsRelative17d5n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridRelative17d5n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative17d5n128[i.val]!⟩

theorem supportGridValidRelative17d5n128 : supportGridRelative17d5n128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (271/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1135287911039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1560233783101/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6135287911039/5000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6135287911039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(271/80:ℚ)) ⟨6135287911039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13830809605179/10000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13830809605179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(271/80:ℚ)) ⟨13830809605179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (271/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139656613/113481250:ℚ),(4904442861/2269625000:ℚ),(720403/1000000:ℚ),(1135287911039/5000000000000:ℚ),(1560233783101/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0750_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0750_0_valid : cap_relativeHlawka330Band1Box0750_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0750_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0750_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0750_1_valid : cap_relativeHlawka330Band1Box0750_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0750_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0750_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0750_2_valid : cap_relativeHlawka330Band1Box0750_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0750_2) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0750_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0750_3_valid : cap_relativeHlawka330Band1Box0750_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0750_3) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0750_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0750_4_valid : cap_relativeHlawka330Band1Box0750_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0750_4) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0750 : ChartReplay 128 97 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 425748437253605561412867606892597273007471642779835573281472619306821372941463614211003465902760924293054413540220575859060822644106694768695736571866772847391982995745509321030015919730199652554117525730271386449581406457162971113453441861408518173450891258434016995681757209080683025730318074272206064225300625074571499128563651782716162438116358493619034654640969252937288440677483849273931634386727409983726407621735667181675712890285967193717965932974538462310548110555893310480766445826714728059011646903090210334871569071964272442992323551006650014950413669701516684887487224176087202302627468862160208355901117627285328393288412602102257593154031441806671776301686823150282338639388126473498266433696779396801063535386876411901179295226760221860770866543419521930997931870989956136259620675864969098165699398038567167135663997644419311541079065763635068422054210279203126579984935054776229272632137124076962918726576725113997412878922975443772643787208676327231769175141553569855381985190265193129777453394947096236903261306855700430351065106535482366816214855373727973813003519464967706377399623420766323650918232195313707167076497942515861204003767140071152243657576909962861378098944091739734800473996460343817560659082058599253792303838353133884192909255267111929375432482130983787925130263396659645974615715885098266860102583882155758292580404847921431155179659546506068997442040698564543325124208102824447813182000565072321298543683159209670832986623298053886016955722776991223223739958148739305711501575219307786764951756923198277226217507474313883014380469046549416368068930170701438656517055981993395095473795267910652664563870656934744572109701402925067059820597754236426381270450100332362876796791396536822616591307883103994560045278187331232705495863175727376868701008333567833744304041451791500176976702319793968106089934948064692749575824210074094596349095129474093009164599872279958675915282983319780246227738604078728385824379701913500728166132297564064527769189543371271959204386278067892477734171362942001118346648399010577289851851711514504980443712960311048643199488825459513432041999598684856684095352001746318205010968351795758107605978212209197131718892060069605377438791180540176408522527048647776715944659320005350691538943734715221599430434526600259000410926133465736156821579400757558263084746628261708655656583715125585589185364604069582003666903807261582896975164005432696234555059429903704414288612650287598275465274061911690136781598891091489055714777237679442070173175124 j.val
  caps := ![cap_relativeHlawka330Band1Box0750_0,cap_relativeHlawka330Band1Box0750_1,cap_relativeHlawka330Band1Box0750_2,cap_relativeHlawka330Band1Box0750_3,cap_relativeHlawka330Band1Box0750_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0750_0 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3795395631112392352558423924408129961253113781591252430671721126448001373894480664421195843546429273211012775784275959952862707260294494706435736486317259028028689167568657339895088066744588216726665844495178387215092554680250006369645077490090240 (-62009164489947280132359/14185156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_1 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805017523845175765101578418173970086214343002969763711490499620051090324614010817296279694005090868354597883857202776621246435085618261272566676684199109441357999258232458409669135455067725005587878213963079509991862937130492633375363498313330817 (-9946618830663427707665373/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_2 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3806059791804283672077994560911675171415534655134232088307504861901747086297903050240985121171962442468890416659665221421723291519915020783514170045886121025145742808246162994440851874938462143248396034530360851643293554268118560344398131894206722 (-9949343309177909319785493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_3 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805729907418375744408568175757523501608546096854306389906460948234339384876263588273228643324447517897672834860109232422953258627458733260727424861228256719032021396155187101227374935308031039983444060484164323190543349856414425873060757289877760 (-497424055235233610340747/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_4 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3806273116172272616861862873258139615953295069900609549587042408392647319714734686071723526812876498036043520393418578231224060261406931470648336939918332010900108100733544979608991325037413720331577563573960343378109394525416608770580392752676993 (-4974950435269999786842963/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_5 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805524553411387755067055382684169921108977782669216924233287906691718016790195837853362564485273120873312729234848404442497131301198414773089146852986041110556436900839589038685281652318578578409581951196636354571283864640682215603098584652931201 (-9947944103228497408607709/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_6 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805431748194886872261508854219856498335174573589109768084563455644708845488652281276063944933649391951170111226155383261678775119058722917654536256902959249914745447297115059158264737211703789366665663592426875732226826247121660979183756312547457 (-2486925353271982778609289/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_7 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805179692039937820761628931843426157860833137389261115906587204514295928973853305527096661182469653393702834701163453277800009501065404259985446900843280774303541768536032257440371428788980023529958471946088121109935202352091930714105139087245441 (-1243380321816731482356207/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_8 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3804886038935577062982826361390202334189122346036948137222133481312196566804519779407294923799874918916887618384236786609108436583116194426846833349643790240848426567668369354489113481795396167149476725403372944123112259268461879945294790216433923 (-9946274889763387561006479/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_9 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805093398556280863540790624598470679752930754134334562579694315019680514919599691825597201306827395676393908323702524105456948480758112929803048232603137366360324407526090176041430899437759888135694503343572145237736139051966711625968077361692932 (-9946817145524219627957709/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_10 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805952556587798179765740455784413772318308695394425588602441559565691255405306253673969620129370043970744655069524212588993099012160800900464977401748614526120242581088002240237535950346623053934327525306710440141771422811781334795242351504441602 (-397962520546417020999/90785000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_11 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805728526931012658592086754612819700885848996778326529064696331463948680572834072597977666419605024032507959840071223510798449599244861467290504032787647015207390254568148879667267501048609128152948515218880773879707326612737121466642270737187074 (-4974238790228459377646601/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0750_12 : ReplayLeaf 97 5 := (decodeReplayLeaf 16 3805549584512442493425346441822691967359578622849457899426369437118758551625150001964083292859372021752069556540056712882420978957401853787888027192250507338615841177920445404754327395874007511347392734422371598568801516636849282891973541540708610 (-397920380812956623902197/90785000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0750 : ChartTree 97 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0750_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0750_1)
        (.leaf leaf_relativeHlawka330Band1Box0750_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0750_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0750_4)
            (.leaf leaf_relativeHlawka330Band1Box0750_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0750_6)
            (.leaf leaf_relativeHlawka330Band1Box0750_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0750_8)
              (.leaf leaf_relativeHlawka330Band1Box0750_9))
            (.leaf leaf_relativeHlawka330Band1Box0750_10))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0750_11)
            (.leaf leaf_relativeHlawka330Band1Box0750_12)))))

private def supportIndex_relativeHlawka330Band1Box0750 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0750_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0750.support (supportIndex_relativeHlawka330Band1Box0750 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0750_through97 : ∀ j : Fin 33, ((model_relativeHlawka330Band1Box0750.support (supportIndex_relativeHlawka330Band1Box0750 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0750 : ∀ j, ((model_relativeHlawka330Band1Box0750.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0750 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0750_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0750 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0750_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0750_0_valid : leaf_relativeHlawka330Band1Box0750_0.Valid model_relativeHlawka330Band1Box0750 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0750_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_1_valid : leaf_relativeHlawka330Band1Box0750_1.Valid model_relativeHlawka330Band1Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0750_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_2_valid : leaf_relativeHlawka330Band1Box0750_2.Valid model_relativeHlawka330Band1Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0750_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_3_valid : leaf_relativeHlawka330Band1Box0750_3.Valid model_relativeHlawka330Band1Box0750 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0750_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_4_valid : leaf_relativeHlawka330Band1Box0750_4.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0750_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_5_valid : leaf_relativeHlawka330Band1Box0750_5.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0750_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_6_valid : leaf_relativeHlawka330Band1Box0750_6.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band1Box0750_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_7_valid : leaf_relativeHlawka330Band1Box0750_7.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0750_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_8_valid : leaf_relativeHlawka330Band1Box0750_8.Valid model_relativeHlawka330Band1Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0750_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_9_valid : leaf_relativeHlawka330Band1Box0750_9.Valid model_relativeHlawka330Band1Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0750_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_10_valid : leaf_relativeHlawka330Band1Box0750_10.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0750_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_11_valid : leaf_relativeHlawka330Band1Box0750_11.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0750_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0750_12_valid : leaf_relativeHlawka330Band1Box0750_12.Valid model_relativeHlawka330Band1Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0750_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0750 : tree_relativeHlawka330Band1Box0750.Valid model_relativeHlawka330Band1Box0750 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0750_0_valid,⟨leaf_relativeHlawka330Band1Box0750_1_valid,leaf_relativeHlawka330Band1Box0750_2_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0750_3_valid,⟨⟨⟨leaf_relativeHlawka330Band1Box0750_4_valid,leaf_relativeHlawka330Band1Box0750_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0750_6_valid,leaf_relativeHlawka330Band1Box0750_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0750_8_valid,leaf_relativeHlawka330Band1Box0750_9_valid⟩,leaf_relativeHlawka330Band1Box0750_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0750_11_valid,leaf_relativeHlawka330Band1Box0750_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0750 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0750.orders model_relativeHlawka330Band1Box0750.signs := by
    simpa only [model_relativeHlawka330Band1Box0750,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0750.orders model_relativeHlawka330Band1Box0750.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0750.orders model_relativeHlawka330Band1Box0750.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0750.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0750_0_valid
    · exact cap_relativeHlawka330Band1Box0750_1_valid
    · exact cap_relativeHlawka330Band1Box0750_2_valid
    · exact cap_relativeHlawka330Band1Box0750_3_valid
    · exact cap_relativeHlawka330Band1Box0750_4_valid
  have hExtra : model_relativeHlawka330Band1Box0750.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0750.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0750,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0750.signs i (model_relativeHlawka330Band1Box0750.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0750 p (271/80 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0750,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0750 valid_relativeHlawka330Band1Box0750
private def cap_relativeHlawka330Band1Box0751_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0751_1_valid : cap_relativeHlawka330Band1Box0751_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0751_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0751_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0751_3_valid : cap_relativeHlawka330Band1Box0751_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0751_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0751 : ChartReplay 128 36 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 24849025616171052098037527415233946034582761349668463885751632061727533294352658202563635230606441721589506868854359171487950762285750219560896547552213955577699980879906490209613332574363999322350224202015874094717245096763870242644747361157462002417697155179625948222263451526042492595910702804884799416339045395123732140536977342245150195351058268723672116633835590533196131846399199160848289938759234766801105746649412613041651687210167174894507580469680556809362548990125360428880709719018401030543703222479965887513684054563825112112691697673744897227352638030139788824649674261146245217418522325977540370680408483337590125972357557539903510366665255607575091602002593868780965765963215280895348534243966652680887378145611839690664113699746242779774549574005202013613027153661916780586016728485685911363582127334227077256750001384806954285079277193870272931401809403645876910831698386299112926531491104667976380304124007510244 j.val
  caps := ![cap_relativeHlawka330Band1Box0750_0,cap_relativeHlawka330Band1Box0751_1,cap_relativeHlawka330Band1Box0750_1,cap_relativeHlawka330Band1Box0751_3,cap_relativeHlawka330Band1Box0750_3,cap_relativeHlawka330Band1Box0750_4,cap_relativeHlawka330Band1Box0750_2]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0751_0 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3806149158825843037952339345998696219692107699971978136034030499417651834263738630012031639044160940988718890951510368872943853395004431706754509017567809244894047422936295343565606295873773586506053626764794586791149654677819468802673310040899840 (-124369712482137678772843/28370312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_1 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3804569672907054871704699533001726660032044924028363494886836255326128943520893277381729480130180586032443156141089494427981742273173827689173596178549336669330060067066728622542158297164581379315003712757130632132689977349110184101373646005387520 (-124318099355198834119093/28370312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_2 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3803617735705967030356782299864471616838776205330307961903556080925888873898790805708554247688874284645321162416943850198641624922713024707822870998020960125474252884159927939423208371857637499907497851526759401301206113095777503334812303444721922 (-497147976736998671683247/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_3 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3805481419693025571189456882907667769337067896377249019348629437298328916137731304159795280224548600322181468402851078966142752705041152159661993174174008603802117873320422768985930705092619362079699370484460789482494179458621281148094740833288450 (-2486957872189334306421789/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_4 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3804896978646756299298408224685631043619447681316041073802102685265596742771494877688200774125616734032011692310369088243340966194839856248811252259463737546440726894575822999579100352049330181583598477342355357757333272431656888614044165327847552 (-9946303693352154990460493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_5 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3806167912616435248233534849049931226653560573286715822539313718668386648539822671121463709978614326325674705055014616346047134005666432959041804640905643536220683956991105841912049150126121731259044229879015841656585921625874949063675668208599298 (-9949625829993762451572993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0751_6 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3803829340976485718243985661387471055239983140844507832491874167863351724314062176629195761965131494754625226221228461234441739284121777241980975502461701556548508022866515529586908168640615417689877587505638030594385027685866125115738217402798208 (-9943512802272648193822993/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0751 : ChartTree 36 7 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0751_0)
      (.leaf leaf_relativeHlawka330Band1Box0751_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0751_2)
          (.leaf leaf_relativeHlawka330Band1Box0751_3))
        (.leaf leaf_relativeHlawka330Band1Box0751_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0751_5)
        (.leaf leaf_relativeHlawka330Band1Box0751_6)))

private theorem support_relativeHlawka330Band1Box0751 : ∀ j, ((model_relativeHlawka330Band1Box0751.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0751_0_valid : leaf_relativeHlawka330Band1Box0751_0.Valid model_relativeHlawka330Band1Box0751 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0751_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_1_valid : leaf_relativeHlawka330Band1Box0751_1.Valid model_relativeHlawka330Band1Box0751 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0751_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_2_valid : leaf_relativeHlawka330Band1Box0751_2.Valid model_relativeHlawka330Band1Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0751_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_3_valid : leaf_relativeHlawka330Band1Box0751_3.Valid model_relativeHlawka330Band1Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0751_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_4_valid : leaf_relativeHlawka330Band1Box0751_4.Valid model_relativeHlawka330Band1Box0751 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0751_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_5_valid : leaf_relativeHlawka330Band1Box0751_5.Valid model_relativeHlawka330Band1Box0751 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0751_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0751_6_valid : leaf_relativeHlawka330Band1Box0751_6.Valid model_relativeHlawka330Band1Box0751 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0751) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0751_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0751 : tree_relativeHlawka330Band1Box0751.Valid model_relativeHlawka330Band1Box0751 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0751_0_valid,leaf_relativeHlawka330Band1Box0751_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0751_2_valid,leaf_relativeHlawka330Band1Box0751_3_valid⟩,leaf_relativeHlawka330Band1Box0751_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0751_5_valid,leaf_relativeHlawka330Band1Box0751_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0751 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0751.orders model_relativeHlawka330Band1Box0751.signs := by
    simpa only [model_relativeHlawka330Band1Box0751,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0751.orders model_relativeHlawka330Band1Box0751.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0751.orders model_relativeHlawka330Band1Box0751.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0751.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0750_0_valid
    · exact cap_relativeHlawka330Band1Box0751_1_valid
    · exact cap_relativeHlawka330Band1Box0750_1_valid
    · exact cap_relativeHlawka330Band1Box0751_3_valid
    · exact cap_relativeHlawka330Band1Box0750_3_valid
    · exact cap_relativeHlawka330Band1Box0750_4_valid
    · exact cap_relativeHlawka330Band1Box0750_2_valid
  have hExtra : model_relativeHlawka330Band1Box0751.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0751.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0751,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0751.signs i (model_relativeHlawka330Band1Box0751.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0751 p (271/80 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0751,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0751 valid_relativeHlawka330Band1Box0751
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0750 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0751 p ha hb X h he ht

#print axioms solution
