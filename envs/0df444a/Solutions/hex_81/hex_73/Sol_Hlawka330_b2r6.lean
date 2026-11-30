-- Prove2me | solution 1 for Hlawka330.b2r6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:57:09.96713+00:00
-- url     : https://prove2.me/submissions/87196f39-89d9-4968-ad01-c2e9ef04ae19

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

def gridExponentsRelative273d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221730398324, 10221730398327), (10444879343477, 10444879343480), (10669434210821, 10669434210824),
  (10895382675428, 10895382675431), (11122712700653, 11122712700656), (11351412527295, 11351412527298), (11581470663317, 11581470663320),
  (11812875874086, 11812875874089), (12045617173106, 12045617173109), (12279683813197, 12279683813200), (12515065278118, 12515065278121),
  (12751751274571, 12751751274574), (12989731724606, 12989731724609), (13228996758361, 13228996758364), (13469536707153, 13469536707156),
  (13711342096867, 13711342096870), (13954403641659, 13954403641662), (14198712237925, 14198712237928), (14444258958543, 14444258958546),
  (14691035047358, 14691035047361), (14939031913909, 14939031913912), (15188241128375, 15188241128378), (15438654416732, 15438654416735),
  (15690263656115, 15690263656118), (15943060870362, 15943060870365), (16197038225744, 16197038225747), (16452188026864, 16452188026867),
  (16708502712715, 16708502712718), (16965974852897, 16965974852900), (17224597143975, 17224597143978), (17484362405983, 17484362405986),
  (17745263579049, 17745263579052), (18007293720162, 18007293720165), (18270446000042, 18270446000045), (18534713700140, 18534713700143),
  (18800090209734, 18800090209737), (19066569023138, 19066569023141), (19334143737010, 19334143737013), (19602808047746, 19602808047749),
  (19872555748976, 19872555748979), (20143380729141, 20143380729144), (20415276969152, 20415276969155), (20688238540131, 20688238540134),
  (20962259601228, 20962259601231), (21237334397507, 21237334397510), (21513457257906, 21513457257909), (21790622593260, 21790622593263),
  (22068824894393, 22068824894396), (22348058730264, 22348058730267), (22628318746177, 22628318746180), (22909599662049, 22909599662052),
  (23191896270725, 23191896270728), (23475203436354, 23475203436357), (23759516092806, 23759516092809), (24044829242146, 24044829242149),
  (24331137953144, 24331137953147), (24618437359844, 24618437359847), (24906722660155, 24906722660158), (25195989114508, 25195989114511),
  (25486232044528, 25486232044531), (25777446831765, 25777446831768), (26069628916444, 26069628916447), (26362773796268, 26362773796271),
  (26656877025239, 26656877025242)
]

def supportGridRelative273d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative273d80n64[i.val]!⟩

theorem supportGridValidRelative273d80n64 : supportGridRelative273d80n64.Valid (273/193:ℚ) (273/193:ℚ) := by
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
private def cap_relativeHlawka330Band2Box0060_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_0_valid : cap_relativeHlawka330Band2Box0060_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_1_valid : cap_relativeHlawka330Band2Box0060_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_2_valid : cap_relativeHlawka330Band2Box0060_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_2) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_3_valid : cap_relativeHlawka330Band2Box0060_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_4_valid : cap_relativeHlawka330Band2Box0060_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_5_valid : cap_relativeHlawka330Band2Box0060_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_6_valid : cap_relativeHlawka330Band2Box0060_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_7_valid : cap_relativeHlawka330Band2Box0060_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0060_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0060_8_valid : cap_relativeHlawka330Band2Box0060_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0060_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0060 : ChartReplay 64 92 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 161633113796517058519535979282198247885714263922883450891680857727465308756152695611194043755732945780043210619966206351719532481146096430407932668645379737340795791232393573926393488888861523471595004097738674437469661275148918022539586600390973301216246507669991512740032045742240184485684879291827843288659671470748830841668243307028352578875959679180826522182605284551407153989549566507105570961835938659593605186001306009240768567710177014280887315147545149177720323657003685120016649341525210716758314547692071525910675919230694776246214947129771465470394035337042956375791050217024032666744700657715073791475914576733919712351981055017657051080793054789033026642580477569968713825206562760144843640929424095547578549683250576143277156404646962541087741781502045802106709683518487897092568125741357158123153793547335873664991097362884121766397250921978584775429499071703661242188229920517439687406099565084004377751858921157936967249437757147264143143527667358892066546072651378215809458313975136473351390489269960464320457431170432705682518094426123254608428062235242633753738192372712471672848617317754298178768844422874680432263065985575946142159153503827714483269653221145290452058648572020898842440135807283922554042816598997285261331630333113881621723161407072278772346141637684123144291823291441522884821804718333092998370639377836153548933641766604520773603945723904323889190045117602620670616215789749048132121212732586052419166514003170961509828776877930190056626842709227508055857012788557052877109203010677850743070784340646699240544444038093183158764816453328453592761037796806004372534490546960215268581734331506745759053266875043977819682374570199316419625169998200470469643369048532460194066570290430756892381339032119590089369483991230538549721216992802306518692978399446041364261411120598239094044973717068299326790897798716537016448244719098564038732180571606667125669836044139945466289294454026953108118010603837785869722993145115207942529290572125005213885678625559948004241015448813409578124606286340297477823442598858571260461199063848504078320747758847394901312736728006202201705802942070933106857720803401468787594031210774709709332865388239596623095557013192748099677102881530649426986038586977439237997477697241205121337055573137005877512081068519600456085328468605704528594159349515147636827633771597922229482980694131130677183190354047407094247803 j.val
  caps := ![cap_relativeHlawka330Band2Box0060_0,cap_relativeHlawka330Band2Box0060_1,cap_relativeHlawka330Band2Box0060_2,cap_relativeHlawka330Band2Box0060_3,cap_relativeHlawka330Band2Box0060_4,cap_relativeHlawka330Band2Box0060_5,cap_relativeHlawka330Band2Box0060_6,cap_relativeHlawka330Band2Box0060_7,cap_relativeHlawka330Band2Box0060_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0060_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3833007452116718033760898288731340206808468523604430693443815721089375291281360333081531204317653298658100422873748274941937109079327441730928608220170983246096264916975942000392968937362179660070384936354922861407592265359720618325491843345514625 (-44147321474646357/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832809599625967238375885585932604601459256766551049004536945058208788648179758593818710142226253217796853785652332575744922107159851808359603401418531817774341070539536327038151967043683865366300265652724791971734545388476820808640047126292693121 (-55181303433600897/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832689575366176249864623667785443597720240789473137585369200556301660492219170248429471143761486582381712666667515906464460348941164447903575058209813372520904168600014932440050496285941720470779759123341911490535366935174620511018449044631707777 (-44143660280066541/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832768601755977987091418846730621099020712595809104594978501215951144864701276440642803578026720692169957425836632669031380205540284994129206545034774986320384910457465626359989741996010893900869937530461568440491603384143759876882882624218488961 (-220722854881490583/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832574890727316865405258223010536422551558712172146886482462086867124394232975739000721221656481741207930021645460613804706611654594598215828862863735705277423708959018475642093930892067747891523456154741891864083527792828173188678765248773316737 (-110355851342991879/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3833466659516919837956562049141545155713837253152397121314576479179346966861648638699106727633796680534624209610930555825193519137681501111089503918391903936407924902116139770935469783577101446419729610931638143918013945902474745648163730639749378 (-44152611212158293/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3833003492983149033960897271682190222511056128863516890938548837844201496506044000418764859254468414665842256701338483665272920619010187136001532680394992592876433298260740699126069492391519004557729520293924640009107922416327418966131638476931330 (-220736380781585397/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3833295791647077349345805704293251445165329998750055971276371737105696980600168816079772000101214953408916272381189576433034023778114421538958864586898636624979067294670934620848764663381458583317587172269486881224856064839890264226558969185239302 (-6898538066519937/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3833131409463147897501708144267186218436903736912195158139679994733611950421182583768839204244080862916007173368330111904355178509610751340050139511315165867718385888647315824884221774847312133927783793880384487343371812432083740500035341922009350 (-27592968097629093/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832725077333644321523354565449480160413675665135888945429926828200049161459820950997029505730517096696248236612075393108789465622230257818999663656411348810138255121872311846518688292771122746380869324519281658722375519937554103754802385995104514 (-220720350271157211/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832214218868519202858445195617626374975020127552507092222783201407805667853433971047012450384311724795499083848346225842126251274867022236377191481554984770628515056207571194575925085527408517310185046964265487607674298498385920246982973706404098 (-27586366173568803/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832560382586538584604099171380638719234235776912091410804385634742739512666010611877309899141594172712601562957987142450590425125831648135461999838041588570118552422026486052728603035787469597701051286455015161984527852518273860797611210299605254 (-220710866259678129/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832361566359326767063350432330615191836488887660189915964500073143522980626252412154768552311203086926076423876527407975008850030160915463912140924425905538252316647449151811499767128584154898681223268673309293265205103053087656805762147106095366 (-220699412975782581/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0060_13 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3832889042766671743525477009367613678547142823694911652451270796826201669904945784015418908174801742609839586960339644711550393806167722082761167652357759212546244688238547252699479011342734513773993846421615263593999487459755308062511196605448455 (-220729789266160173/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0060 : ChartTree 92 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0060_0)
            (.leaf leaf_relativeHlawka330Band2Box0060_1))
          (.leaf leaf_relativeHlawka330Band2Box0060_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0060_3)
          (.leaf leaf_relativeHlawka330Band2Box0060_4)))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0060_5)
            (.leaf leaf_relativeHlawka330Band2Box0060_6))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0060_7)
            (.leaf leaf_relativeHlawka330Band2Box0060_8)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0060_9)
            (.leaf leaf_relativeHlawka330Band2Box0060_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0060_11)
            (.leaf leaf_relativeHlawka330Band2Box0060_12)))))
    (.leaf leaf_relativeHlawka330Band2Box0060_13)

private def supportIndex_relativeHlawka330Band2Box0060 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0060_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0060.support (supportIndex_relativeHlawka330Band2Box0060 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0060_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band2Box0060.support (supportIndex_relativeHlawka330Band2Box0060 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0060 : ∀ j, ((model_relativeHlawka330Band2Box0060.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0060 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0060_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0060 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0060_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0060_0_valid : leaf_relativeHlawka330Band2Box0060_0.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_1_valid : leaf_relativeHlawka330Band2Box0060_1.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_2_valid : leaf_relativeHlawka330Band2Box0060_2.Valid model_relativeHlawka330Band2Box0060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0060_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_3_valid : leaf_relativeHlawka330Band2Box0060_3.Valid model_relativeHlawka330Band2Box0060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_4_valid : leaf_relativeHlawka330Band2Box0060_4.Valid model_relativeHlawka330Band2Box0060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_5_valid : leaf_relativeHlawka330Band2Box0060_5.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_6_valid : leaf_relativeHlawka330Band2Box0060_6.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_7_valid : leaf_relativeHlawka330Band2Box0060_7.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_8_valid : leaf_relativeHlawka330Band2Box0060_8.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_9_valid : leaf_relativeHlawka330Band2Box0060_9.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_10_valid : leaf_relativeHlawka330Band2Box0060_10.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_11_valid : leaf_relativeHlawka330Band2Box0060_11.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0060_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_12_valid : leaf_relativeHlawka330Band2Box0060_12.Valid model_relativeHlawka330Band2Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0060_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0060_13_valid : leaf_relativeHlawka330Band2Box0060_13.Valid model_relativeHlawka330Band2Box0060 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0060) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0060_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0060 : tree_relativeHlawka330Band2Box0060.Valid model_relativeHlawka330Band2Box0060 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0060_0_valid,leaf_relativeHlawka330Band2Box0060_1_valid⟩,leaf_relativeHlawka330Band2Box0060_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0060_3_valid,leaf_relativeHlawka330Band2Box0060_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0060_5_valid,leaf_relativeHlawka330Band2Box0060_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0060_7_valid,leaf_relativeHlawka330Band2Box0060_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0060_9_valid,leaf_relativeHlawka330Band2Box0060_10_valid⟩,⟨leaf_relativeHlawka330Band2Box0060_11_valid,leaf_relativeHlawka330Band2Box0060_12_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0060_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0060 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0060.orders model_relativeHlawka330Band2Box0060.signs := by
    simpa only [model_relativeHlawka330Band2Box0060,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0060.orders model_relativeHlawka330Band2Box0060.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0060.orders model_relativeHlawka330Band2Box0060.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0060.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0060_0_valid
    · exact cap_relativeHlawka330Band2Box0060_1_valid
    · exact cap_relativeHlawka330Band2Box0060_2_valid
    · exact cap_relativeHlawka330Band2Box0060_3_valid
    · exact cap_relativeHlawka330Band2Box0060_4_valid
    · exact cap_relativeHlawka330Band2Box0060_5_valid
    · exact cap_relativeHlawka330Band2Box0060_6_valid
    · exact cap_relativeHlawka330Band2Box0060_7_valid
    · exact cap_relativeHlawka330Band2Box0060_8_valid
  have hExtra : model_relativeHlawka330Band2Box0060.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0060.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0060,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0060.signs i (model_relativeHlawka330Band2Box0060.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0060 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0060,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0060 valid_relativeHlawka330Band2Box0060
private def model_relativeHlawka330Band2Box0061 : ChartReplay 64 44 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 71037837338830816024118987590407256974621742223170866034246226718849298897176100142794689794459497364460170833447697435229797486771254790798372897164421397645989296794759733061175901941696372067900599826961095489706913751551959445315561056794181046741805926588756190596921188546098719531807203247795289871400600474696458365791320815279083446171270005501974656855289625983591932864638589645802022321830248392908209276808731156484926715561980085896591331231082943534015589217204118278722098555427183716136965827325773241875518069998679438271978336930714681978322370090098210792200214969924458212826533096379289581866988377534215933305422143997585836482725326756637756972552877191295539202396236778589298488611899244334480390650272248903045167517144268807096390214107653070416301145035511365311217275974663118473119708130778281405352432675695779833525846200609020931543505649282830101882776963010117429988318067594892544350745972721932988945601556060468166346795447904149520232388599886960619697584137048226564558978052547416442145324059596950610852976250975071407138624410956530399518438135574162666795938144983093704429491570222519461167927 j.val
  caps := ![cap_relativeHlawka330Band2Box0060_7,cap_relativeHlawka330Band2Box0060_4,cap_relativeHlawka330Band2Box0060_8,cap_relativeHlawka330Band2Box0060_0,cap_relativeHlawka330Band2Box0060_3,cap_relativeHlawka330Band2Box0060_6,cap_relativeHlawka330Band2Box0060_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0061_0 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3833133571358452810396851331581116590494828027110665927601245558537383727173229278414744055745303695321985224080589953395083070828114595649037556252271254263963611314063375084341966955448415928785246056004449931889081229534744848982468180185645312 (-27592984049267439/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_1 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3830619443401011684089650899377803919502831692157073904821491968620392804216010376417343055651805559809330028822347270305323798638198074138921916347317900889879489886753639675081667359153682071013383072347268640238752607448092493982136238893105408 (-27574885903916117/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_2 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3831335473544605108906179156762767581660416321431830749833021702608175250171821474934439424344631376492886976841738406394153505087280906798640734026717080690006937039575026431089750430777383926611856241318423334041693942359305562923435691557191939 (-110320161059463329/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_3 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3832626463651445549076225182673013179760221435907855223910284956089392158534532304861638435334049148486708309047969938882684577155255408743453593177010327715147779211816744164234794630452834881351696319243941430452345832426958094976307978902634755 (-55178667248418601/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_4 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3830461937606966206418763609772428341722862922094419010557638585779839405671564684774940585995972979235678204897651172488809942800894698594745823910024449600353629761584879933609481442586748551306837998037564237702204100730797479371805949901545600 (-55147504287803159/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_5 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3832638106629772458478017284104747937541465623489088881047946654885270205021265287286860098766411366107366114765392705274148572064292264653864081706975159121444977673547324253567318418434821724275066494123408414130094774423769480123321740846104835 (-220715342133782579/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0061_6 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3829749345658315157299869791591209043048069884482385257497879377500993625065053366659279059359270188218858756455951482871908795003138431299473997847140820386476921339012942475130823960803705823902496472929212258016097012889350267660071521458569344 (-44109796576121439/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0061 : ChartTree 44 7 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0061_0)
      (.leaf leaf_relativeHlawka330Band2Box0061_1))
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0061_2)
          (.leaf leaf_relativeHlawka330Band2Box0061_3))
        (.leaf leaf_relativeHlawka330Band2Box0061_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0061_5)
        (.leaf leaf_relativeHlawka330Band2Box0061_6)))

private theorem support_relativeHlawka330Band2Box0061 : ∀ j, ((model_relativeHlawka330Band2Box0061.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0061_0_valid : leaf_relativeHlawka330Band2Box0061_0.Valid model_relativeHlawka330Band2Box0061 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0061_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_1_valid : leaf_relativeHlawka330Band2Box0061_1.Valid model_relativeHlawka330Band2Box0061 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0061_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_2_valid : leaf_relativeHlawka330Band2Box0061_2.Valid model_relativeHlawka330Band2Box0061 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0061_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_3_valid : leaf_relativeHlawka330Band2Box0061_3.Valid model_relativeHlawka330Band2Box0061 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0061_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_4_valid : leaf_relativeHlawka330Band2Box0061_4.Valid model_relativeHlawka330Band2Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0061_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_5_valid : leaf_relativeHlawka330Band2Box0061_5.Valid model_relativeHlawka330Band2Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0061_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0061_6_valid : leaf_relativeHlawka330Band2Box0061_6.Valid model_relativeHlawka330Band2Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0061_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0061 : tree_relativeHlawka330Band2Box0061.Valid model_relativeHlawka330Band2Box0061 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0061_0_valid,leaf_relativeHlawka330Band2Box0061_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0061_2_valid,leaf_relativeHlawka330Band2Box0061_3_valid⟩,leaf_relativeHlawka330Band2Box0061_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0061_5_valid,leaf_relativeHlawka330Band2Box0061_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0061 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0061.orders model_relativeHlawka330Band2Box0061.signs := by
    simpa only [model_relativeHlawka330Band2Box0061,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0061.orders model_relativeHlawka330Band2Box0061.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0061.orders model_relativeHlawka330Band2Box0061.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0061.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0060_7_valid
    · exact cap_relativeHlawka330Band2Box0060_4_valid
    · exact cap_relativeHlawka330Band2Box0060_8_valid
    · exact cap_relativeHlawka330Band2Box0060_0_valid
    · exact cap_relativeHlawka330Band2Box0060_3_valid
    · exact cap_relativeHlawka330Band2Box0060_6_valid
    · exact cap_relativeHlawka330Band2Box0060_5_valid
  have hExtra : model_relativeHlawka330Band2Box0061.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0061.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0061,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0061.signs i (model_relativeHlawka330Band2Box0061.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0061 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0061,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0061 valid_relativeHlawka330Band2Box0061
private def model_relativeHlawka330Band2Box0062 : ChartReplay 64 36 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 56903989544012893020538352001748451493729176545712428855806893433489926881401621989822596546090052000535791006145562233617174041944301038442577287925303346182563558013537252994687232024080298304007943767638643724251468199261054562628961702785566390327981176894725886839276169919789288203728836191489800730840003027917029912745326120778894698472785602412088699170616816048065752543288669406791951662202526573723432011633057104618889390375947968582986147640368308336195585558604060407272055180913969450996648945418027154637970373446551358430422790872620442076359754240422448980218326711344871217023337808372135567382377291421676037251348538016039344260508716740328149310459959279961387079104073594161778500900518778441376814982916480657683066126995552526551176786846205115743088572332132362962988807156186100642561113810130075916606024941153347179715408119450311540818895805419529184222595146033771655887486580335628128673991002897076 j.val
  caps := ![cap_relativeHlawka330Band2Box0060_0,cap_relativeHlawka330Band2Box0060_7,cap_relativeHlawka330Band2Box0060_2,cap_relativeHlawka330Band2Box0060_6,cap_relativeHlawka330Band2Box0060_5,cap_relativeHlawka330Band2Box0060_4,cap_relativeHlawka330Band2Box0060_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0062_0 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3832820643524871926471403819918936229401767635340822403229299227249871518437130170013318862952339703545041822433208579482195086772157237430285982802191831228491690498329749069490423708064387271402517786567095930330552750512804909599096822532567169 (-27590731653497331/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_1 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3833089942748393903098179694751318447544401273977075679573228848458911148358774738708740173790464554500564191604244154166000868450778767268786000991097125527332033497075527354328427800053002009292447560018625339108244819908917922772760721947558146 (-22074136151717433/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_2 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3832164964121282970126930380981442036198111548360857924209800196152970944404901988690920415663690353825040181673258473491346844270170942480738469931439547737106375275829138814548050638363661181270305438471887258933119802663678437346152751003033730 (-44137617919606101/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_3 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3827313957574430901246878036767237892379974684289584446663543382308103291487227797460826436180312970754853037210230158882374981938283766376456545767239359213184566041394564082049662309401149065055145194161754261261302685012588622985487341300678916 (-110204363777362101/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_4 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3832792070041149969155158698994642186419988126804168462226085518021911363573376084395601464188149665194748699745334461316615414601403044651006944817758826640835940230142069513748407503957795637263651639285941747030751706268472968322757276126871810 (-6897631411695951/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_5 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3832014412857915068053268219157251471934669568129345999591419485527973470050627625956092102747403630019092205387460185917654492748145997018958011623702348238594818048340793633427435508909388041274586887116444803001814507458730412573742551084417154 (-220679420135500191/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0062_6 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3829643881633163779127586856919598790707022465981059732190271848100431769713476209697760573970713707969483930524870279802111189932247317333830257505527899639021900664692255379760790514304922378445049123694137554756834772734694073819406667754176772 (-110271453266772933/25000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0062 : ChartTree 36 7 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0062_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0062_1)
          (.leaf leaf_relativeHlawka330Band2Box0062_2))
        (.leaf leaf_relativeHlawka330Band2Box0062_3))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0062_4)
          (.leaf leaf_relativeHlawka330Band2Box0062_5))
        (.leaf leaf_relativeHlawka330Band2Box0062_6)))

private theorem support_relativeHlawka330Band2Box0062 : ∀ j, ((model_relativeHlawka330Band2Box0062.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0062_0_valid : leaf_relativeHlawka330Band2Box0062_0.Valid model_relativeHlawka330Band2Box0062 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0062_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_1_valid : leaf_relativeHlawka330Band2Box0062_1.Valid model_relativeHlawka330Band2Box0062 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0062_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_2_valid : leaf_relativeHlawka330Band2Box0062_2.Valid model_relativeHlawka330Band2Box0062 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0062_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_3_valid : leaf_relativeHlawka330Band2Box0062_3.Valid model_relativeHlawka330Band2Box0062 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0062_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_4_valid : leaf_relativeHlawka330Band2Box0062_4.Valid model_relativeHlawka330Band2Box0062 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0062_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_5_valid : leaf_relativeHlawka330Band2Box0062_5.Valid model_relativeHlawka330Band2Box0062 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0062_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0062_6_valid : leaf_relativeHlawka330Band2Box0062_6.Valid model_relativeHlawka330Band2Box0062 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0062) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0062_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0062 : tree_relativeHlawka330Band2Box0062.Valid model_relativeHlawka330Band2Box0062 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0062_0_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0062_1_valid,leaf_relativeHlawka330Band2Box0062_2_valid⟩,leaf_relativeHlawka330Band2Box0062_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0062_4_valid,leaf_relativeHlawka330Band2Box0062_5_valid⟩,leaf_relativeHlawka330Band2Box0062_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0062 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0062.orders model_relativeHlawka330Band2Box0062.signs := by
    simpa only [model_relativeHlawka330Band2Box0062,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0062.orders model_relativeHlawka330Band2Box0062.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0062.orders model_relativeHlawka330Band2Box0062.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0062.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0060_0_valid
    · exact cap_relativeHlawka330Band2Box0060_7_valid
    · exact cap_relativeHlawka330Band2Box0060_2_valid
    · exact cap_relativeHlawka330Band2Box0060_6_valid
    · exact cap_relativeHlawka330Band2Box0060_5_valid
    · exact cap_relativeHlawka330Band2Box0060_4_valid
    · exact cap_relativeHlawka330Band2Box0060_8_valid
  have hExtra : model_relativeHlawka330Band2Box0062.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0062.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0062,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0062.signs i (model_relativeHlawka330Band2Box0062.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0062 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0062,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0062 valid_relativeHlawka330Band2Box0062
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0060 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0061 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0062 p ha hb X h he ht

#print axioms solution
