-- Prove2me | solution 1 for Hlawka330.b2r10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:59:26.035452+00:00
-- url     : https://prove2.me/submissions/21718faf-d6ee-417e-94a9-cbcdddaa7125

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
private def cap_relativeHlawka330Band2Box0100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_0_valid : cap_relativeHlawka330Band2Box0100_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_1_valid : cap_relativeHlawka330Band2Box0100_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_2_valid : cap_relativeHlawka330Band2Box0100_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_2) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_3_valid : cap_relativeHlawka330Band2Box0100_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_4_valid : cap_relativeHlawka330Band2Box0100_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_5_valid : cap_relativeHlawka330Band2Box0100_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0100_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0100_6_valid : cap_relativeHlawka330Band2Box0100_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0100_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0100 : ChartReplay 64 88 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 9179988429465173698776670565989501332680449214541094227131956946360162523255184579783619203963144111711049265453338844406193892758016260893969024428110659069003320405213266211847792723184942132207084967806901974815691509143819810906914204366941621779527904871691011544043566456098246191526778524297033931227302123630081021083390149404248759389327483166738018660928132840993196646999320409504486744659789377970377907688594728537364727973711492657542142927407837675030670578353579185310594333702769090074880553499633125350733218254936808207034571260474706896833560364394178659999215307412518977350555675058166032853437270625920335735574779789709705726322607655565400940472848174892863905881797801240833747178848578580847838194859178186993366400861437939164283573339030210766558372012344298986126324753574172708910452383054797242126524940476554756656855720687946565499250200578117285606342464230613675411797287971140856674589743025110911854678044298297844098499628504673102202852861010610787127459069125544133204544851439784706747377359565296014892662081406611289213744005864143029573789736174516775369601832843369429135280090475329263003722421482835575234626531523893708243161104792579327134730490934101566833852316757428431492271027693328144355589222986751659965839651499577613673532321844083075495891475844430033812439117647398701693783143208778888926603992798658228950618321046534339103868367242712541896482523797450110386962054817943373433432318846334128964811327897287544699721722020264985708219028285226420466355824112380352872662397311306484152926262476034587545912701136366401731568886460150401436633317778830439417913886957739193927676626493239236471368967921856125888370626407310951547301527199779801804904641268968604249661877739110261388994644692599485155719822757188981248292744576610235874881109765030880709754296931620030584920428250366318083438840591798881998416835895486126978194083808568927932503205854440532811783578234655260975459803474955488524987757568133581372705891331760482704538038996965190565795750490682442767370287604657324635331366972341194530744843107482867601864841277265231776194728459643268547497734500439621955449758836010414243170457729440020903502817525337548537368126001147090692865929589165615035310313102594663225125824028517265181535776988 j.val
  caps := ![cap_relativeHlawka330Band2Box0100_0,cap_relativeHlawka330Band2Box0100_1,cap_relativeHlawka330Band2Box0100_2,cap_relativeHlawka330Band2Box0100_3,cap_relativeHlawka330Band2Box0100_4,cap_relativeHlawka330Band2Box0100_5,cap_relativeHlawka330Band2Box0100_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0100_0 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832992162567999464175910708554047949195504698795344312802166567486226402951572783119332810724782057549006971417895471840365278196996749390189919903268367161670873146254856713280455713596225906351241370796985081676885064960917482567675504131727489 (-220735726273789809/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_1 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832843486683690990970277949181010574248706343224616390067287037532683898955352054191469281636203653420391634279267183358016592335008634462863971836433011592177139544842398492530734714970000608821326486812567748795284861703005506181408947367391361 (-110363583618421173/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_2 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832689679553901763612369833193464923839474925846086791077481878072714596832891594027859703863463472164259804697545302987042099607767387027611886103849238281939672228966113282917083681548006864181547945584112992310736194365008580450096376030675073 (-110359153777828389/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_3 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832777405618784149948465529126493466252654169245342258668155392485321232081254650030893692662379127080608060470385746672123085951236410645961731293491527775494578343394882397527187662831697605923206929842488616839330325271482195619721600144863361 (-220723361181558597/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_4 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832702468597208303475365296849210656195874525146961191790995472481417004953065566743457087429164685976951859006143329585002491542391072918084767201551041182088029615226822322664668729118710454696120968886734490056260807854508170311834286049636481 (-220719048151216737/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_5 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832982941954290767131501814873230364970203748442469288248612474688968349161245013148629705042174027719631800806142507877757523958386547860511255743651207496800243034433011691528287464103136182521005222792532807060528359347886123068075646787637379 (-110367601158780567/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_6 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3831152702227122735305431946081403531528790162977285605743741022638579606770763277511547250504112666015606441667611481634185474956722247801712171325378154434475687585952664382159402954928127609389577193834782974385684719099460843178255149466624131 (-220629798274453353/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_7 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3833397296538658954188955020904417956899738551541327063010939302991827122964935229247386401692400714050841494544573895077257003373114876906386430202157201675835443666189469784214302098908705079881569587532445435188225022863168245745617818646675717 (-4415181175193289/1000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_8 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832136052027452953640286025510826162989073344730438934251066065121674620299621999893897314638541312495656366942294155018359297432520516994423768958279305226401952487854693147332846255593248547700499902115888611995469799492406820070238125016154373 (-55171606409348643/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_9 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3833041287080579087548439481294786763872704146347894976681202874172035786821830508090259444041132204758990239518437075566564897917973354045461580439823262555221538872760995790180505957290913245081977612278490786426451320571650708408827172822888579 (-220738556051947299/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_10 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832149231774730071922731406923974933006517227356893933149617766372002979927803483307714323319837676348422550167320445552713221836354564818851370808635425364045390144624231517478401253268296214783351098883199124223342916816749768351650535527874821 (-220687188003283293/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_11 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3832154727677250637081403991003899383634480577511237234839754288790654434564546955790940206589786254641448534544751770585836762617097726878788204189238109026117503569937148496395860303139221564337186561840445740184618065999662392097090704277700869 (-44137500435244419/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0100_12 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3833191395546113007080386292595331778221662170531233741143551390049936398692739876569799554193302850870718254373613465563343915696806249450835229426040048659637764754610619835880984749236864007822708002122231880414754581667238863453701267298648326 (-220747201085921793/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0100 : ChartTree 88 7 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0100_0)
            (.leaf leaf_relativeHlawka330Band2Box0100_1))
          (.leaf leaf_relativeHlawka330Band2Box0100_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0100_3)
          (.leaf leaf_relativeHlawka330Band2Box0100_4)))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0100_5)
            (.leaf leaf_relativeHlawka330Band2Box0100_6))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0100_7)
            (.leaf leaf_relativeHlawka330Band2Box0100_8)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0100_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0100_10)
            (.leaf leaf_relativeHlawka330Band2Box0100_11)))))
    (.leaf leaf_relativeHlawka330Band2Box0100_12)

private def supportIndex_relativeHlawka330Band2Box0100 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0100_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0100.support (supportIndex_relativeHlawka330Band2Box0100 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0100_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band2Box0100.support (supportIndex_relativeHlawka330Band2Box0100 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0100 : ∀ j, ((model_relativeHlawka330Band2Box0100.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0100 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0100_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0100 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0100_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0100_0_valid : leaf_relativeHlawka330Band2Box0100_0.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0100_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_1_valid : leaf_relativeHlawka330Band2Box0100_1.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0100_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_2_valid : leaf_relativeHlawka330Band2Box0100_2.Valid model_relativeHlawka330Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0100_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_3_valid : leaf_relativeHlawka330Band2Box0100_3.Valid model_relativeHlawka330Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0100_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_4_valid : leaf_relativeHlawka330Band2Box0100_4.Valid model_relativeHlawka330Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0100_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_5_valid : leaf_relativeHlawka330Band2Box0100_5.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0100_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_6_valid : leaf_relativeHlawka330Band2Box0100_6.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0100_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_7_valid : leaf_relativeHlawka330Band2Box0100_7.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0100_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_8_valid : leaf_relativeHlawka330Band2Box0100_8.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0100_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_9_valid : leaf_relativeHlawka330Band2Box0100_9.Valid model_relativeHlawka330Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0100_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_10_valid : leaf_relativeHlawka330Band2Box0100_10.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0100_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_11_valid : leaf_relativeHlawka330Band2Box0100_11.Valid model_relativeHlawka330Band2Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0100_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0100_12_valid : leaf_relativeHlawka330Band2Box0100_12.Valid model_relativeHlawka330Band2Box0100 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0100) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0100_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0100 : tree_relativeHlawka330Band2Box0100.Valid model_relativeHlawka330Band2Box0100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0100_0_valid,leaf_relativeHlawka330Band2Box0100_1_valid⟩,leaf_relativeHlawka330Band2Box0100_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0100_3_valid,leaf_relativeHlawka330Band2Box0100_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0100_5_valid,leaf_relativeHlawka330Band2Box0100_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0100_7_valid,leaf_relativeHlawka330Band2Box0100_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0100_9_valid,⟨leaf_relativeHlawka330Band2Box0100_10_valid,leaf_relativeHlawka330Band2Box0100_11_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0100_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0100 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0100.orders model_relativeHlawka330Band2Box0100.signs := by
    simpa only [model_relativeHlawka330Band2Box0100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0100.orders model_relativeHlawka330Band2Box0100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0100.orders model_relativeHlawka330Band2Box0100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0100.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0100_0_valid
    · exact cap_relativeHlawka330Band2Box0100_1_valid
    · exact cap_relativeHlawka330Band2Box0100_2_valid
    · exact cap_relativeHlawka330Band2Box0100_3_valid
    · exact cap_relativeHlawka330Band2Box0100_4_valid
    · exact cap_relativeHlawka330Band2Box0100_5_valid
    · exact cap_relativeHlawka330Band2Box0100_6_valid
  have hExtra : model_relativeHlawka330Band2Box0100.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0100.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0100.signs i (model_relativeHlawka330Band2Box0100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0100 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0100 valid_relativeHlawka330Band2Box0100
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0100 p ha hb X h he ht

#print axioms solution
