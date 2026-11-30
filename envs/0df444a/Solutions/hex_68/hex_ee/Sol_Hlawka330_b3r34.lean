-- Prove2me | solution 1 for Hlawka330.b3r34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:29:06.258142+00:00
-- url     : https://prove2.me/submissions/65bc914e-9f2e-4e04-b6a7-c5369d33752a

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

def gridExponentsRelative111d32n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109943988967, 10109943988970), (10220233750210, 10220233750213), (10330867698825, 10330867698828),
  (10441844269232, 10441844269235), (10553161914803, 10553161914806), (10664819107481, 10664819107484), (10776814337428, 10776814337431),
  (10889146112669, 10889146112672), (11001812958754, 11001812958757), (11114813418425, 11114813418428), (11228146051289, 11228146051292),
  (11341809433506, 11341809433509), (11455802157484, 11455802157487), (11570122831571, 11570122831574), (11684770079774, 11684770079777),
  (11799742541465, 11799742541468), (11915038871110, 11915038871113), (12030657737997, 12030657738000), (12146597825969, 12146597825972),
  (12262857833172, 12262857833175), (12379436471799, 12379436471802), (12496332467848, 12496332467851), (12613544560883, 12613544560886),
  (12731071503798, 12731071503801), (12848912062590, 12848912062593), (12967065016140, 12967065016143), (13085529155990, 13085529155993),
  (13204303286135, 13204303286138), (13323386222813, 13323386222816), (13442776794305, 13442776794308), (13562473840733, 13562473840736),
  (13682476213871, 13682476213874), (13802782776952, 13802782776955), (13923392404487, 13923392404490), (14044303982080, 14044303982083),
  (14165516406253, 14165516406256), (14287028584274, 14287028584277), (14408839433986, 14408839433989), (14530947883643, 14530947883646),
  (14653352871746, 14653352871749), (14776053346889, 14776053346892), (14899048267598, 14899048267601), (15022336602181, 15022336602184),
  (15145917328584, 15145917328587), (15269789434238, 15269789434241), (15393951915922, 15393951915925), (15518403779623, 15518403779626),
  (15643144040395, 15643144040398), (15768171722231, 15768171722234), (15893485857926, 15893485857929), (16019085488955, 16019085488958),
  (16144969665341, 16144969665344), (16271137445535, 16271137445538), (16397587896293, 16397587896296), (16524320092561, 16524320092564),
  (16651333117355, 16651333117358), (16778626061647, 16778626061650), (16906198024258, 16906198024261), (17034048111741, 17034048111744),
  (17162175438282, 17162175438285), (17290579125586, 17290579125589), (17419258302782, 17419258302785), (17548212106314, 17548212106317),
  (17677439679846, 17677439679849), (17806940174164, 17806940174167), (17936712747078, 17936712747081), (18066756563330, 18066756563333),
  (18197070794501, 18197070794504), (18327654618919, 18327654618922), (18458507221573, 18458507221576), (18589627794024, 18589627794027),
  (18721015534316, 18721015534319), (18852669646900, 18852669646903), (18984589342541, 18984589342544), (19116773838245, 19116773838248),
  (19249222357177, 19249222357180), (19381934128578, 19381934128581), (19514908387694, 19514908387697), (19648144375698, 19648144375701),
  (19781641339615, 19781641339618), (19915398532250, 19915398532253), (20049415212115, 20049415212118), (20183690643360, 20183690643363),
  (20318224095700, 20318224095703), (20453014844354, 20453014844357), (20588062169970, 20588062169973), (20723365358562, 20723365358565),
  (20858923701449, 20858923701452), (20994736495184, 20994736495187), (21130803041498, 21130803041501), (21267122647234, 21267122647237),
  (21403694624289, 21403694624292), (21540518289551, 21540518289554), (21677592964845, 21677592964848), (21814917976872, 21814917976875),
  (21952492657153, 21952492657156), (22090316341972, 22090316341975), (22228388372324, 22228388372327), (22366708093857, 22366708093860),
  (22505274856822, 22505274856825), (22644088016020, 22644088016023), (22783146930747, 22783146930750), (22922450964750, 22922450964753),
  (23061999486168, 23061999486171), (23201791867491, 23201791867494), (23341827485508, 23341827485511), (23482105721260, 23482105721263),
  (23622625959989, 23622625959992), (23763387591099, 23763387591102), (23904390008106, 23904390008109), (24045632608593, 24045632608596),
  (24187114794167, 24187114794170), (24328835970413, 24328835970416), (24470795546858, 24470795546861), (24612992936919, 24612992936922),
  (24755427557868, 24755427557871), (24898098830791, 24898098830794), (25041006180544, 25041006180547), (25184149035715, 25184149035718),
  (25327526828586, 25327526828589), (25471138995091, 25471138995094), (25614984974782, 25614984974785), (25759064210789, 25759064210792),
  (25903376149784, 25903376149787), (26047920241941, 26047920241944), (26192695940908, 26192695940911), (26337702703761, 26337702703764),
  (26482939990979, 26482939990982)
]

def supportGridRelative111d32n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative111d32n128[i.val]!⟩

theorem supportGridValidRelative111d32n128 : supportGridRelative111d32n128.Valid (111/79:ℚ) (111/79:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1109/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2214105753603/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (151595627009/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12214105753603/10000000000000 : ℝ) ^ (1109/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12214105753603/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1109/320:ℚ)) ⟨12214105753603, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13730062023693/10000000000000 : ℝ) ^ (1109/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13730062023693/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1109/320:ℚ)) ⟨13730062023693, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1109/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9642635971/7652100000:ℚ),(13454758299/6376750000:ℚ),(727283/1000000:ℚ),(2214105753603/10000000000000:ℚ),(151595627009/1000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0340_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000017/625000000000:ℚ),(5349/3125000:ℚ),(5349/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_0_valid : cap_relativeHlawka330Band3Box0340_0.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_0) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(185425207/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623794043767/625000000000:ℚ),(85539/50000000:ℚ),(214349/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_1_valid : cap_relativeHlawka330Band3Box0340_1.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_1) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(40969045599/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000017/625000000000:ℚ),(5349/3125000:ℚ),(47149/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_2_valid : cap_relativeHlawka330Band3Box0340_2.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_2) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(40969045599/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623794043767/625000000000:ℚ),(214349/12500000:ℚ),(85539/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_3_valid : cap_relativeHlawka330Band3Box0340_3.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_3) (p:=(1109/320:ℚ)) (caps:=![⟨(185425207/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(185425207/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000017/625000000000:ℚ),(47149/5000000:ℚ),(5349/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_4_valid : cap_relativeHlawka330Band3Box0340_4.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_4) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(185425207/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623794043767/625000000000:ℚ),(214349/12500000:ℚ),(188497/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_5_valid : cap_relativeHlawka330Band3Box0340_5.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_5) (p:=(1109/320:ℚ)) (caps:=![⟨(185425207/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(40969045599/5000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(47149/5000000:ℚ),(47149/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_6_valid : cap_relativeHlawka330Band3Box0340_6.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_6) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0340_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623794043767/625000000000:ℚ),(188497/20000000:ℚ),(214349/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0340_7_valid : cap_relativeHlawka330Band3Box0340_7.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0340_7) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(40969045599/5000000000000:ℚ),(40969045599/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0340 : ChartReplay 128 58 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n128 (by decide) (111/79:ℚ) 9308376425291185990876399892617889392343067617065102651980209745538721282294897488534426172052206652264478902015053643465744025383565936161033103287008924187700061813102105756373626456779422812966319848338486023580241740786385033762106924232629557818835987771132026547802561943977659827068662928209165426511667326592853610347528193819682971278716568359909085804749133033303243749904555219137096714016580112437669235946521925698551562397584198394243244748331682146590371110213150055917420419993292834303105258093160820058293138655165068002832881278703067435893677135675708045600786561903872850782414984747589849020338073033728108200701361324660268017667472133094765644185808837109029800405052505247467757983925854277889584228349745476902947711563888964102484500741699400924460302520018336967446129777373540204083988907589843773334000870207493441044408939865149489956424041676738060924735667291357720544975574868969523316128584209077786607145888345531628932198544615362816757206744571437653109824025802287627720185370213079553634593141637193368362325489064391577933690987824556427853991295458989502809633774182034081568539346216458471578574068519973854416600452849567549565181755090796043514928040638852989432989671310444186834876730420605086587570518816220950192265888689830712783108273143026698208935353292605094280567083852463968427729795343273422857134324735217046899793399250405537184098798718992228340296347452926538251901622912970111746953634197856677905813746512369403234263928543321473660949544 j.val
  caps := ![cap_relativeHlawka330Band3Box0340_0,cap_relativeHlawka330Band3Box0340_1,cap_relativeHlawka330Band3Box0340_2,cap_relativeHlawka330Band3Box0340_3,cap_relativeHlawka330Band3Box0340_4,cap_relativeHlawka330Band3Box0340_5,cap_relativeHlawka330Band3Box0340_6,cap_relativeHlawka330Band3Box0340_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0340_0 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3959435949067365682619683353906531837049734725011767423389413609564366991148852309850644541785808544707595539984331243715776741058869000538104811285628654532531998934921593749573784517593044937731101481174229883488902523394675851822372315216253184 (-113594540120565687725113/24909179687500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_1 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3955325717248917005155933125399682389737069108914796811091623307485917502024672182914565482435923522780260377704583545454939866946292682680948723405982616697914027433386255466926511621476503447200823357178280927292967946424924206907955692192174336 (-3631251770136612180322857/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_2 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3955416178241595035293352653399948905096935217335137097727029321238207906103499383956034197120316354623522944054010694266552539509655416684671581800908322379158438691784293000225175531460106778541215764770884073958680756177109724686781091325972736 (-907833712959445950029029/199273437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_3 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3959054361522672024101755587748058521147795177422951327557130439755929467773261169880808088581513190079440104907798718368560063929192869385968266920227269390588286841880119497587464696846037163506828503626232982309299141855528020135965216377020544 (-1817337447050669144419241/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_4 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3955302431292265316638933386658463829013666884020723357017339889014355574843852377345505406798140718309822888121370185110243697425182500099157856192925622436834551993521557541267692976532567088310774144554355628618884756972315190826103508398280963 (-1815615172023311580952299/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_5 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3959455874969870526916558964557155854604032157505860594356794511150458263295920584453088762910674650654328187937449374686772938388809752750331051494997969809393286028027691051580124269512281789388474348277736255966386084072121359031904873809481988 (-1817521779872592065321049/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_6 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3959312642894220149146817749495504245208576541525530849091902169637642482494699409086938221899912196160728000854078893501352661716358392209034440288257192777618320136240614991940050403544424949610319359715519186914669972818706376078483551414161668 (-58158591409751735125155679/12753500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_7 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3959324806811174606124236104080952454582527692100033773276068035541887413861448989999465771835656500859862645102786046905383354804405842228708259551379046706660704667178042452561022180017810906821608827878338553885947794895782453134606999021166722 (-3634923164425886522887991/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_8 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3952978914778651447823125478765318661984757153123766602494481911262444535190869691712834872604192691392713594803648072404778396480699676363585966328349837749670404144833755212774507977686046791585284358103046913845301750619018106764874391207772290 (-1161311111536714173129/255070000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_9 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3955827329053403626559966083451677264033714966410564756013668918605892628933868997389136897563636353623271684093137788339343878941823776631954589908315587736616453680508418726986514840060956459525022706834473239804534740708538527786639696806604930 (-1815856123880216669623683/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0340_10 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3956991626886019526983359237729996609784509048794049912814717186820102426554005441443214267774010425907435355386090555344975932627232634499605792399244391977863487263257699396293879212277934806377486691101619383685430553619968623476705162828361858 (-58124498189973358542655679/12753500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0340 : ChartTree 58 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0340_0)
              (.leaf leaf_relativeHlawka330Band3Box0340_1))
            (.leaf leaf_relativeHlawka330Band3Box0340_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0340_3)
            (.leaf leaf_relativeHlawka330Band3Box0340_4)))
        (.leaf leaf_relativeHlawka330Band3Box0340_5))
      (.leaf leaf_relativeHlawka330Band3Box0340_6))
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0340_7)
          (.leaf leaf_relativeHlawka330Band3Box0340_8))
        (.leaf leaf_relativeHlawka330Band3Box0340_9))
      (.leaf leaf_relativeHlawka330Band3Box0340_10))

private theorem support_relativeHlawka330Band3Box0340 : ∀ j, ((model_relativeHlawka330Band3Box0340.support j).witness).Valid supportGridRelative111d32n128 (111/79:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0340_0_valid : leaf_relativeHlawka330Band3Box0340_0.Valid model_relativeHlawka330Band3Box0340 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0340_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_1_valid : leaf_relativeHlawka330Band3Box0340_1.Valid model_relativeHlawka330Band3Box0340 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0340_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_2_valid : leaf_relativeHlawka330Band3Box0340_2.Valid model_relativeHlawka330Band3Box0340 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0340_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_3_valid : leaf_relativeHlawka330Band3Box0340_3.Valid model_relativeHlawka330Band3Box0340 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0340_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_4_valid : leaf_relativeHlawka330Band3Box0340_4.Valid model_relativeHlawka330Band3Box0340 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0340_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_5_valid : leaf_relativeHlawka330Band3Box0340_5.Valid model_relativeHlawka330Band3Box0340 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0340_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_6_valid : leaf_relativeHlawka330Band3Box0340_6.Valid model_relativeHlawka330Band3Box0340 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0340_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_7_valid : leaf_relativeHlawka330Band3Box0340_7.Valid model_relativeHlawka330Band3Box0340 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0340_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_8_valid : leaf_relativeHlawka330Band3Box0340_8.Valid model_relativeHlawka330Band3Box0340 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0340_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_9_valid : leaf_relativeHlawka330Band3Box0340_9.Valid model_relativeHlawka330Band3Box0340 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0340_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0340_10_valid : leaf_relativeHlawka330Band3Box0340_10.Valid model_relativeHlawka330Band3Box0340 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0340) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0340_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0340 : tree_relativeHlawka330Band3Box0340.Valid model_relativeHlawka330Band3Box0340 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0340_0_valid,leaf_relativeHlawka330Band3Box0340_1_valid⟩,leaf_relativeHlawka330Band3Box0340_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0340_3_valid,leaf_relativeHlawka330Band3Box0340_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0340_5_valid⟩,leaf_relativeHlawka330Band3Box0340_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0340_7_valid,leaf_relativeHlawka330Band3Box0340_8_valid⟩,leaf_relativeHlawka330Band3Box0340_9_valid⟩,leaf_relativeHlawka330Band3Box0340_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0340 (p : ℝ) (hpa : (1109/320 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9642635971/7652100000 : ℝ) (13454758299/6376750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0340.orders model_relativeHlawka330Band3Box0340.signs := by
    simpa only [model_relativeHlawka330Band3Box0340,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0340.orders model_relativeHlawka330Band3Box0340.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0340.orders model_relativeHlawka330Band3Box0340.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0340.caps j).Valid (1109/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0340_0_valid
    · exact cap_relativeHlawka330Band3Box0340_1_valid
    · exact cap_relativeHlawka330Band3Box0340_2_valid
    · exact cap_relativeHlawka330Band3Box0340_3_valid
    · exact cap_relativeHlawka330Band3Box0340_4_valid
    · exact cap_relativeHlawka330Band3Box0340_5_valid
    · exact cap_relativeHlawka330Band3Box0340_6_valid
    · exact cap_relativeHlawka330Band3Box0340_7_valid
  have hExtra : model_relativeHlawka330Band3Box0340.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0340.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0340,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0340.signs i (model_relativeHlawka330Band3Box0340.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0340 p (1109/320 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n128,support_relativeHlawka330Band3Box0340,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0340 valid_relativeHlawka330Band3Box0340
private def cap_relativeHlawka330Band3Box0341_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000017/625000000000:ℚ),(7749/25000000:ℚ),(5349/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0341_0_valid : cap_relativeHlawka330Band3Box0341_0.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0341_0) (p:=(1109/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(671385079/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(671385079/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0341_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(312445245321/312500000000:ℚ),(15567/5000000:ℚ),(4279/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0341_2_valid : cap_relativeHlawka330Band3Box0341_2.Valid (1109/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0341_2) (p:=(1109/320:ℚ)) (caps:=![⟨(671385079/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(671385079/10000000000000:ℚ),(185425207/250000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(185425207/250000000000:ℚ),(185425207/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0341 : ChartReplay 128 93 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n128 (by decide) (111/79:ℚ) 23328086186847407573513233470653876325684459426423982666559398205389816159523725574319865856088230950961411444577782369242179257062300101705309980127228626629744562095938350398780034944007509202383551986179023717180551901111451355945530634503872347274227578852194092490195646944491161362178646687455019597446627577335826962819073548590950651307943077054354940397981154436165266789819003133441251608318759943986480517602411464742828694325705404464268332048411269694645354551429608537976527604331737924871074760053892950862760743308626406764564484106390952960528157589331312291153203815372769239568981087840682299399648537486485866238086219455980788888019058365665184657107545254039271012757822717189677224056595917736768020320825655362723562591511639826100938142809598071007309293959316191393709979017750284951627299891098810363674974577113285814191387459654833311226084210879176209980721297657885792166763217697272195447724431652189475489229776423233707177088205207012976847199378244790219179399574335098799603745041057133037687419964249057729154009060440644328121066567865700406783649537794950731444916867532483550659441475870719132401523358262290763180642304171910552405774431669961798681110213055072313928143256327305192485236692697910778771102750591506849821516445676139599929496142005566997519525817731831543085192616846469291074669584967074702172865042433046976628283854733398446246274833000002901014102148443540550474747896251925352728097485846967716998077484909050610683977058961545038491484847196462351446200162869338472806110333337628423222738357721341277583381951932004615322161283119074218197344386791499367070603870219256703133688074836662616478509197895439504653465909236177094837176268520234827477499770875255750764623516238973459961784772478506308025442813055756168681582243769975584193553733030402371655948452995735468425943579768473626186806981926835018141742407946856801571381764439708672166668816221345148111596833319569808926881107243187066307894321658487922338345405712263495436423137093708420028254823488371640404418696162331630358727759166158898932021761428110891641619210326473583540042518967161150713900256905517590122584155673104694450470591526731847738562890555753121493122797667192836573633336888530280216318394039038738717639663577847968990222661696508014472996172291378646185556783185309332244261912604123926134419378018996331515360926979289187356242325040569454605361169048362 j.val
  caps := ![cap_relativeHlawka330Band3Box0341_0,cap_relativeHlawka330Band3Box0340_0,cap_relativeHlawka330Band3Box0341_2,cap_relativeHlawka330Band3Box0340_1,cap_relativeHlawka330Band3Box0340_3,cap_relativeHlawka330Band3Box0340_4,cap_relativeHlawka330Band3Box0340_5,cap_relativeHlawka330Band3Box0340_6,cap_relativeHlawka330Band3Box0340_7,cap_relativeHlawka330Band3Box0340_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0341_0 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959497237496899984832356559685626581994578857720701970732781501739665539084696204757087033429208355354670799372868135575475377398060919518284365598117331605169417770870684666507400352037044317454845598679075708965862446770437969679761136755404929 (-3635081508053050988560357/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_1 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959771954482148248861928280756335210706386856072345361232105469861346074101624089718682509894025267540001012956446320728255320213648816086791373077702363977659319725776473652755390625781369494524740057125189258646952408048117459487402863232061698 (-1817666845615328073089799/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_2 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3956781141633549896879292521577986176904023827841771526579209446208016925414280887601973916674909767810865930786796302890853104414135573301054162520901146517192254244652860136663770178346216460711359645845437992705153675828813292454065843612647554 (-3632587877605826371794241/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_3 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3958906961938001501602825678306594693513569974044388429628108127967287211447203418311694405961929671876845749271998928000271057905620685567387802276619735447963684775512790676516077658572857909726067317954342248631455331883017906677097565289222401 (-3634539533636510007807723/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_4 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3955637629252173938701097402190798847567597793678784899928694720893587322907976892110921881533171756845633734906138316514978059476182295701729928558338035848273430178045001281339001524024908576950698137636125629763471949771797132299500104487833857 (-3631538143391121007332723/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_5 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959079835421560150960761006257114611179243061836181018018018675299561924363636867757864210416890792154661628491115849072973737434708072790136856873339162357149541128639794543919396144078795315824904362279284553010903999752006604286935759145504896 (-1817349152868174632517433/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_6 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3958580229230790405314875259915134346887719319825285218940462597515380510895237431594477393459560894552603932274224410386323858070356084478371543014886842990864054540213865121471172615036632130641635660793959817840258927128839717677234872488124544 (-1162956665551328286057/255070000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_7 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3957333883564332021858652457970728626648632778091313070278986288081085488855486576799658216376697583636307195377129435396060743201878738931540451596350053596445953713573194135045483423643539537723948798806670915444502692497010514213063557357015300 (-3633095401434518256005759/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_8 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959154459879959089480197117456562097534712075398591013939842839365504181997987355069081180597804974305892695801902743248972144905295037722087614778525959006114161259554274767920166089382198321866068479343564537657477051597302284374316363838165249 (-3634766794982607117347857/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_9 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959171129916041913592617515372228857017853456146660981859170965450729099444448839092094190716273133506056968253554625551052721114857425247649639008869116361445628879470851425017437755137921494787279657217511380294881792172393352977174153310277892 (-227173884400457237127447/49818359375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_10 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3958171709159050467893333230787617742780080351045018055677739066917004878249616787202274783011128885992689523860359134717716291772522576474251826700799341184708334581756275565849288974379728324064157152264943631958481232522142577891773816185590021 (-908466131126638811391529/199273437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_11 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3959703971991250580624340975062403045925637503936791162410162178771852734240295939604736860121008843132050788359851798891042976993707093083867817193103860496549011009737533286097900962628741682156714533594970159028485748268408978752507728774312066 (-3635271246937423529791607/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_12 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3958881435945250862527580563665066873678812528724203305056406470797606686942867415224804038527143797731648864640350264288012155110527485896636640112256607594120516372481517312577739349626392662466394095642986603740626888595598875074187120326926466 (-908629017670229792524587/199273437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_13 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3957548275856507990685681600846696236822712340386656909648225993128431556731989111526459607804364822483342110246218097684971406914497184661334665917239133800249545229301053895438152829089662970462897085301306103676304008862959680621544608991064194 (-3633292265780045073129107/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0341_14 : ReplayLeaf 93 10 := (decodeReplayLeaf 16 3956023592681340256538218329828664266754024577332349183378719992679490793462755885474086751128106837142639727942816451224378234648144393143504489310399188614752829099470284513399312588252460606507688971436076165004933413269832997297964487258833026 (-1815946237548056659542433/398546875000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0341 : ChartTree 93 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0341_0)
                (.leaf leaf_relativeHlawka330Band3Box0341_1))
              (.leaf leaf_relativeHlawka330Band3Box0341_2))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0341_3)
              (.leaf leaf_relativeHlawka330Band3Box0341_4)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0341_5)
              (.leaf leaf_relativeHlawka330Band3Box0341_6))
            (.leaf leaf_relativeHlawka330Band3Box0341_7)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0341_8)
          (.leaf leaf_relativeHlawka330Band3Box0341_9)))
      (.leaf leaf_relativeHlawka330Band3Box0341_10))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0341_11)
          (.leaf leaf_relativeHlawka330Band3Box0341_12))
        (.leaf leaf_relativeHlawka330Band3Box0341_13))
      (.leaf leaf_relativeHlawka330Band3Box0341_14))

private def supportIndex_relativeHlawka330Band3Box0341 {n : ℕ} (start : ℕ) (h : start+n≤93)
    (j : Fin n) : Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0341_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0341.support (supportIndex_relativeHlawka330Band3Box0341 0 (by decide) j)).witness).Valid supportGridRelative111d32n128 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0341_through93 : ∀ j : Fin 29, ((model_relativeHlawka330Band3Box0341.support (supportIndex_relativeHlawka330Band3Box0341 64 (by decide) j)).witness).Valid supportGridRelative111d32n128 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0341 : ∀ j, ((model_relativeHlawka330Band3Box0341.support j).witness).Valid supportGridRelative111d32n128 (111/79:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0341 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0341_through64 a
    rwa [hEq] at hValid
  by_cases ht93 : j.val<93
  · let a : Fin 29 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0341 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0341_through93 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0341_0_valid : leaf_relativeHlawka330Band3Box0341_0.Valid model_relativeHlawka330Band3Box0341 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0341_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_1_valid : leaf_relativeHlawka330Band3Box0341_1.Valid model_relativeHlawka330Band3Box0341 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0341_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_2_valid : leaf_relativeHlawka330Band3Box0341_2.Valid model_relativeHlawka330Band3Box0341 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0341_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_3_valid : leaf_relativeHlawka330Band3Box0341_3.Valid model_relativeHlawka330Band3Box0341 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0341_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_4_valid : leaf_relativeHlawka330Band3Box0341_4.Valid model_relativeHlawka330Band3Box0341 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0341_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_5_valid : leaf_relativeHlawka330Band3Box0341_5.Valid model_relativeHlawka330Band3Box0341 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0341_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_6_valid : leaf_relativeHlawka330Band3Box0341_6.Valid model_relativeHlawka330Band3Box0341 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0341_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_7_valid : leaf_relativeHlawka330Band3Box0341_7.Valid model_relativeHlawka330Band3Box0341 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0341_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_8_valid : leaf_relativeHlawka330Band3Box0341_8.Valid model_relativeHlawka330Band3Box0341 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0341_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_9_valid : leaf_relativeHlawka330Band3Box0341_9.Valid model_relativeHlawka330Band3Box0341 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0341_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_10_valid : leaf_relativeHlawka330Band3Box0341_10.Valid model_relativeHlawka330Band3Box0341 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0341_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_11_valid : leaf_relativeHlawka330Band3Box0341_11.Valid model_relativeHlawka330Band3Box0341 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0341_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_12_valid : leaf_relativeHlawka330Band3Box0341_12.Valid model_relativeHlawka330Band3Box0341 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0341_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_13_valid : leaf_relativeHlawka330Band3Box0341_13.Valid model_relativeHlawka330Band3Box0341 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0341_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0341_14_valid : leaf_relativeHlawka330Band3Box0341_14.Valid model_relativeHlawka330Band3Box0341 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0341) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0341_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0341 : tree_relativeHlawka330Band3Box0341.Valid model_relativeHlawka330Band3Box0341 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0341_0_valid,leaf_relativeHlawka330Band3Box0341_1_valid⟩,leaf_relativeHlawka330Band3Box0341_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0341_3_valid,leaf_relativeHlawka330Band3Box0341_4_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0341_5_valid,leaf_relativeHlawka330Band3Box0341_6_valid⟩,leaf_relativeHlawka330Band3Box0341_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0341_8_valid,leaf_relativeHlawka330Band3Box0341_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0341_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0341_11_valid,leaf_relativeHlawka330Band3Box0341_12_valid⟩,leaf_relativeHlawka330Band3Box0341_13_valid⟩,leaf_relativeHlawka330Band3Box0341_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0341 (p : ℝ) (hpa : (1109/320 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9642635971/7652100000 : ℝ) (13454758299/6376750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0341.orders model_relativeHlawka330Band3Box0341.signs := by
    simpa only [model_relativeHlawka330Band3Box0341,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0341.orders model_relativeHlawka330Band3Box0341.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0341.orders model_relativeHlawka330Band3Box0341.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0341.caps j).Valid (1109/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0341_0_valid
    · exact cap_relativeHlawka330Band3Box0340_0_valid
    · exact cap_relativeHlawka330Band3Box0341_2_valid
    · exact cap_relativeHlawka330Band3Box0340_1_valid
    · exact cap_relativeHlawka330Band3Box0340_3_valid
    · exact cap_relativeHlawka330Band3Box0340_4_valid
    · exact cap_relativeHlawka330Band3Box0340_5_valid
    · exact cap_relativeHlawka330Band3Box0340_6_valid
    · exact cap_relativeHlawka330Band3Box0340_7_valid
    · exact cap_relativeHlawka330Band3Box0340_2_valid
  have hExtra : model_relativeHlawka330Band3Box0341.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0341.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0341,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0341.signs i (model_relativeHlawka330Band3Box0341.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0341 p (1109/320 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n128,support_relativeHlawka330Band3Box0341,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0341 valid_relativeHlawka330Band3Box0341
private def model_relativeHlawka330Band3Box0342 : ChartReplay 128 64 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n128 (by decide) (111/79:ℚ) 2034323198001990742382412817963353827245901341996178960284586431442254791651356527825600972050579563790909475273540419836025870782566847216741794691036992539739464226152100809713662501953571819606382959541073221230499960943862749059824232168583304067264364084926648678303184705873201001436248052600533168299048255177747995704573028866091359871233201350850894259570514665098015407839046209780290569944983602394178982335839536930353741616904210114392834010480017188349215767322560035239327293892938279043770131148042350050365926065661015655675568519510223055134324971123838985831648196324557216198312024846179031671454624129204760381041962526426342347978410358587102917224719185212147589220636834983206813290122170820150722306223936526068103034915847277111707512510387872243782752246200330911132578189678631124372782892306094439445973977737588662010663431487653680618827520578173215552230985343319012152951035176914733535046976709971245721721881165822530169280914182927448217728049788702191803164030999368926218440867377917221454497247594805306987909154508477748793628058124137264929230622202619260855289436786471670067648998269190273623316872292806300364394642825439840698266651441613333709442751622231505556283589924374380641341091565467727170599559191342677197020415476025571388856291545156832491099504378913395891002602739848677498341776783762701973552063544364054182790585650418157035824366167253547884076566431949730577716234203650365046678245880363615255723008204512199661121663615477282664851030844022562549775047518572341488423690417988738631772743843927401477508113312484623999657659537401888359590811792146854298617096584967532024544995801803708516 j.val
  caps := ![cap_relativeHlawka330Band3Box0340_0,cap_relativeHlawka330Band3Box0340_3,cap_relativeHlawka330Band3Box0340_4,cap_relativeHlawka330Band3Box0340_1,cap_relativeHlawka330Band3Box0340_2,cap_relativeHlawka330Band3Box0340_7,cap_relativeHlawka330Band3Box0340_5,cap_relativeHlawka330Band3Box0340_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0342_0 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959805268507381046629101219001073351663669997080087954385052623218188409797331747187388801939971407413799068034510453539755615317620713663496150375981153019356299459859153735157481662406330624218264400464306438243160791766612356331066372489515264 (-1817682103729325917942433/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_1 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3956541379630211712483160061085467299597140055217410187377690622214553220423487292395018503708531517018252182683379872008534488232925208596294387827897014246151955179666753465866883271239635628682637863959959718441018805991078783812477756872102144 (-1816183900198529382736183/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_2 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959737937189767492678251557387689443220641246437899400962579946933205824257139331275484459347585881322430277163352814374473694776159272584475877328262474817916339187824286523330301442676519861224101918547901656286002873695547920598395700822184192 (-1817651241478146023937991/398546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_3 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959477962767679941499315736103640557214453561620403111147686666248007710182260832293940453828595180961835992502946590312825259866177578594473255868434543704168320218170318198587918295228838950698158010763187485709949973861930797196709570978365570 (-3635063796457623812279107/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_4 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959537714428261209636387158355645310218858507117482177512037507263393485630226261846424321760435455791383041577357314853436196068300892035066321787824550047535552188130762987698791403529531120717617897093707370711179832460652942181465955349074180 (-454389828794384355291529/99636718750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_5 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959346243435698542545043125685003030320285137809542897376792435244839456413081313466565920008912442843452000760870965751697427450558569064923186853101345657697630904149555515339448087278542395622565197246161377687375574816202088441817953763291264 (-3634942875575762793831741/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_6 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3954846505805416871484184038957894695527040643302639140587414616779270850231591897929693614705067393830707111985339421302437737629414047092735607798724289405287701706240516032572964383734611164538859935562007011796111694177105758192552696231846016 (-907702950180425526480837/199273437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_7 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959258803887061773115253858402329348932438413691239449690511377451792332113767848230896622706407795745848996797807944941553038517901235832863843646445289087766782102857728186664966217659207202559683970966190395483985224878447877518541680532430976 (-908715653563113676922779/199273437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_8 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3957868418690080148265535155916982374707975624494091281088918172394531604575169598524558849203326954895705238492707268090765488198753979716605237529526609117384586036076946549126398800702988212651374898173888044636487844600676686692422006468632704 (-3633586072945819957560357/797093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0342_9 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3959395602370661035307231310165054190560933037430448309275466800189599751309621529501761084132255710615322456065744617626159712027705173481285009462890382474398545958267625784898757513579820455947936636363380638985459241685312692028939315334648071 (-29079905077125058116476751/6376750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0342 : ChartTree 64 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0342_0)
              (.leaf leaf_relativeHlawka330Band3Box0342_1))
            (.leaf leaf_relativeHlawka330Band3Box0342_2))
          (.leaf leaf_relativeHlawka330Band3Box0342_3))
        (.leaf leaf_relativeHlawka330Band3Box0342_4))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0342_5)
            (.leaf leaf_relativeHlawka330Band3Box0342_6))
          (.leaf leaf_relativeHlawka330Band3Box0342_7))
        (.leaf leaf_relativeHlawka330Band3Box0342_8)))
    (.leaf leaf_relativeHlawka330Band3Box0342_9)

private theorem support_relativeHlawka330Band3Box0342 : ∀ j, ((model_relativeHlawka330Band3Box0342.support j).witness).Valid supportGridRelative111d32n128 (111/79:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0342_0_valid : leaf_relativeHlawka330Band3Box0342_0.Valid model_relativeHlawka330Band3Box0342 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0342_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_1_valid : leaf_relativeHlawka330Band3Box0342_1.Valid model_relativeHlawka330Band3Box0342 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0342_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_2_valid : leaf_relativeHlawka330Band3Box0342_2.Valid model_relativeHlawka330Band3Box0342 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0342_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_3_valid : leaf_relativeHlawka330Band3Box0342_3.Valid model_relativeHlawka330Band3Box0342 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0342_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_4_valid : leaf_relativeHlawka330Band3Box0342_4.Valid model_relativeHlawka330Band3Box0342 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0342_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_5_valid : leaf_relativeHlawka330Band3Box0342_5.Valid model_relativeHlawka330Band3Box0342 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0342_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_6_valid : leaf_relativeHlawka330Band3Box0342_6.Valid model_relativeHlawka330Band3Box0342 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0342_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_7_valid : leaf_relativeHlawka330Band3Box0342_7.Valid model_relativeHlawka330Band3Box0342 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0342_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_8_valid : leaf_relativeHlawka330Band3Box0342_8.Valid model_relativeHlawka330Band3Box0342 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0342_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0342_9_valid : leaf_relativeHlawka330Band3Box0342_9.Valid model_relativeHlawka330Band3Box0342 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0342) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0342_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0342 : tree_relativeHlawka330Band3Box0342.Valid model_relativeHlawka330Band3Box0342 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0342_0_valid,leaf_relativeHlawka330Band3Box0342_1_valid⟩,leaf_relativeHlawka330Band3Box0342_2_valid⟩,leaf_relativeHlawka330Band3Box0342_3_valid⟩,leaf_relativeHlawka330Band3Box0342_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0342_5_valid,leaf_relativeHlawka330Band3Box0342_6_valid⟩,leaf_relativeHlawka330Band3Box0342_7_valid⟩,leaf_relativeHlawka330Band3Box0342_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0342_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0342 (p : ℝ) (hpa : (1109/320 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9642635971/7652100000 : ℝ) (13454758299/6376750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0342.orders model_relativeHlawka330Band3Box0342.signs := by
    simpa only [model_relativeHlawka330Band3Box0342,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0342.orders model_relativeHlawka330Band3Box0342.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0342.orders model_relativeHlawka330Band3Box0342.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0342.caps j).Valid (1109/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0340_0_valid
    · exact cap_relativeHlawka330Band3Box0340_3_valid
    · exact cap_relativeHlawka330Band3Box0340_4_valid
    · exact cap_relativeHlawka330Band3Box0340_1_valid
    · exact cap_relativeHlawka330Band3Box0340_2_valid
    · exact cap_relativeHlawka330Band3Box0340_7_valid
    · exact cap_relativeHlawka330Band3Box0340_5_valid
    · exact cap_relativeHlawka330Band3Box0340_6_valid
  have hExtra : model_relativeHlawka330Band3Box0342.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0342.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0342,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0342.signs i (model_relativeHlawka330Band3Box0342.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0342 p (1109/320 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n128,support_relativeHlawka330Band3Box0342,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0342 valid_relativeHlawka330Band3Box0342
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1109/320 : ℝ)≤p) (hb : p≤(111/32 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9642635971/7652100000 : ℝ) (13454758299/6376750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0340 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0341 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0342 p ha hb X h he ht

#print axioms solution
