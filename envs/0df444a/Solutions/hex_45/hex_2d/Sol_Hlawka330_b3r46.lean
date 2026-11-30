-- Prove2me | solution 1 for Hlawka330.b3r46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:06.702626+00:00
-- url     : https://prove2.me/submissions/08b242c8-4916-4cb8-b245-b5d1a2838324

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

def gridExponentsRelative557d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219910405829, 10219910405832), (10441188611996, 10441188611999), (10663822207784, 10663822207787),
  (10887799079219, 10887799079222), (11113107397702, 11113107397705), (11339735609234, 11339735609237), (11567672424198, 11567672424201),
  (11796906807660, 11796906807663), (12027427970157, 12027427970160), (12259225358934, 12259225358937), (12492288649620, 12492288649623),
  (12726607738292, 12726607738295), (12962172733924, 12962172733927), (13198973951186, 13198973951189), (13437001903578, 13437001903581),
  (13676247296874, 13676247296877), (13916701022864, 13916701022867), (14158354153380, 14158354153383), (14401197934570, 14401197934573),
  (14645223781439, 14645223781442), (14890423272610, 14890423272613), (15136788145313, 15136788145316), (15384310290587, 15384310290590),
  (15632981748673, 15632981748676), (15882794704607, 15882794704610), (16133741483976, 16133741483979), (16385814548861, 16385814548864),
  (16639006493928, 16639006493931), (16893310042679, 16893310042682), (17148718043845, 17148718043848), (17405223467921, 17405223467924),
  (17662819403824, 17662819403827), (17921499055691, 17921499055694), (18181255739781, 18181255739784), (18442082881498, 18442082881501),
  (18703974012527, 18703974012530), (18966922768061, 18966922768064), (19230922884141, 19230922884144), (19495968195076, 19495968195079),
  (19762052630966, 19762052630969), (20029170215304, 20029170215307), (20297315062660, 20297315062663), (20566481376443, 20566481376446),
  (20836663446748, 20836663446751), (21107855648260, 21107855648263), (21380052438240, 21380052438243), (21653248354566, 21653248354569),
  (21927438013851, 21927438013854), (22202616109608, 22202616109611), (22478777410479, 22478777410482), (22755916758527, 22755916758530),
  (23034029067567, 23034029067570), (23313109321562, 23313109321565), (23593152573061, 23593152573064), (23874153941689, 23874153941692),
  (24156108612675, 24156108612678), (24439011835439, 24439011835442), (24722858922203, 24722858922206), (25007645246657, 25007645246660),
  (25293366242657, 25293366242660), (25580017402965, 25580017402968), (25867594278019, 25867594278022), (26156092474747, 26156092474750),
  (26445507655408, 26445507655411)
]

def supportGridRelative557d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative557d160n64[i.val]!⟩

theorem supportGridValidRelative557d160n64 : supportGridRelative557d160n64.Valid (557/397:ℚ) (557/397:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0460_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_0_valid : cap_relativeHlawka330Band3Box0460_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_1_valid : cap_relativeHlawka330Band3Box0460_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_2_valid : cap_relativeHlawka330Band3Box0460_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_2) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_3_valid : cap_relativeHlawka330Band3Box0460_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_3) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_4_valid : cap_relativeHlawka330Band3Box0460_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_5_valid : cap_relativeHlawka330Band3Box0460_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_5) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_6_valid : cap_relativeHlawka330Band3Box0460_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_6) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0460_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0460_7_valid : cap_relativeHlawka330Band3Box0460_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0460_7) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0460 : ChartReplay 64 108 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n64 (by decide) (557/397:ℚ) 499964283184462470832860350438316764667648563574194103572164463645235371323630802868916140513573526157930771203646218321270656512102711672107119458040855609376417080647873543691547341568435951985853312817187576901067964283637616661077308096576942103853369748502406950645274155491794815930733641991599321005616570727102743068679748155938465220207566484382544362512115616853290182506386604069405050418240118820492248307957883776275125564610975638797775127266508915689593161685359628179650805588032530527721111193292647465061287070956485813184341226632544843890906430450347049365348339837921768601335805452786260588740542895357819909260256253116368485089695166533112480505528711763521662323848540839204257602997393234541704983821719704910570804590421389270849068664168578547638443324966255588265898920514439661177224241810830683658378625620186305377914179454558006205781212305015651830215548223916050080395646936264100297800224659488571742191411471184177513729517308069847364348750050177887781982644779797085612619680561455186668994958163276231942131090112995926781531007743421270740800256951577526397417249291901526110988705883561516070109510888661998730392641610325626903132233548931714596126795734852899770535368384739289525577168009315247237581215164283187750685159619123331308495118231281427798051739912100497515462912859443670905061406143347289378925719549751766554784836395475388928706422302029760614104008388407504713246602980655866502006292816346298700703858177797479300394429059368832870316765234427233958643449225361367624786292029794157819838760393325877179132161978379153289676911467346749630610653581836319940804621232462868853377517234608755094953822417928426144782556580780503615062184688904314058956184540865431074491318206965640326393475745475453651727115137001668774395461034086034632606846570814068539237155493186780861402829961202389174207603617949096954565146280547871403554752491252455288555196171558700100565490379650730629749682371427363704587686669900059294050541594211917400940100435388704154293548911893096420457902108271684506651853104054113065649726223490634841462884502956658642052773927341359994901916964956008417091406658881931946646473306681830806030668346382729330609277118928247568113413469734899136586953158440836266850341484672785262628208843000852991124965086410399378711223597504016164147075796863202136949179489088752124085485748317725976030240342180112259542206799797257031382949699373916803329505474391501840258058173128362055399310965620151449915436089483782070081720433771978279510064486010488067394621051138961013928781818405563626680967883458968231663692435035939892295595570416250231466346734086211608645517765597527124843120773716076658238449273407076888021775953855548530577706926652725024080178818159870995211519416379326862943302177638659711101456 j.val
  caps := ![cap_relativeHlawka330Band3Box0460_0,cap_relativeHlawka330Band3Box0460_1,cap_relativeHlawka330Band3Box0460_2,cap_relativeHlawka330Band3Box0460_3,cap_relativeHlawka330Band3Box0460_4,cap_relativeHlawka330Band3Box0460_5,cap_relativeHlawka330Band3Box0460_6,cap_relativeHlawka330Band3Box0460_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0460_0 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3977239313180772485630328416629119887445582863129232388826410308773791979004120762492299035704022256283283328190387993933315357134785324526563261403848572846610401269950314705191092099798122421866564810180339619902421765962221476090138548403159169 (-366124735584349312019997/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_1 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975876355402533061990977992470408096478984392322141388126651566940134282872981719633572558736927245568575046984355762821395593475078321533018160347185106956873231132165633689325581185412223388635814774678086564717977529483379864478629836830732417 (-73199852768223332883/15985000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_2 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975968874102789971097346713078221942044660807225384277531780993299153447776462950887493087877574518721790112991745345594279277943173214558792957897466717871211597737247969075508579752790961377044663396015095239531453124634876458269253713763364993 (-228754862728467089950353/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_3 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975841478561417783876063976461401578042090637095648809098846332963539781139323398318593194624274649727558352896510097475472135438568675322227024146938286601949414202043418944662254808934195749301178349940536166329832098957728855061271525304778881 (-146398420523811583803/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_4 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3967227732307637461842067753267794550953073602707004575177621870471062173053809942453812106769871127222346510454174978677836810016994887895093943747664388694163630067154024019760541557558692033825889809354048546565951719734233714029954101169815681 (-456503891816228064746169/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_5 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3977003015419308085596847571255745497313197234296655505337169698923031590058527387510539868370238887369220792060970542828444613439118964497542787693492966172575385684059007324116255883023705781523083486218319785572617073839269035639501632103358723 (-457628717444246844547581/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_6 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3976098014788563845839300486777879057720061592878364953406593935832124480143767184965819080317214445516139311589387019818392168541886825082043372972995351520866182015962537368190802608730631450796086779429845883268616100471234897952500659535847683 (-1830098342836305798727809/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_7 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975935377749036572210802059139518160971538405048411760866090127467802947491355959062775598348257847330504671544052110795631864919385871437412459179191131588458663662679435730041149981129963589153659694466563826143388884887826055998254330297295107 (-457505881749916027136493/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_8 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3976980302495145673825740032327290619295554670581647870370994977265159034128720070736744578655248175288212481451917021321803800210472916556803284738028308394014864283236532121151813132103417413469892881586483215859616941677091473023662308537770246 (-3661008964034326991362911/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_9 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975779226395423230505192626065753400101854960628018269156436055123266938588691369115263166295318359732077008053862331904440585399436190216602684625128545034567017678275375272656462838377631394809530535345124071034197608134914284118284556645240962 (-3659903186316550678868589/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_10 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3975828689518110741819867517604986607887995317055577678269410464467149990184284199126929364331674599328619470153718225218713540803453932027273194642520844323820068420647116838705158327975229565036041350625392135880487573692527878856645868164587782 (-36599487577096419369/7992500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_11 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3974340263671421182483901268486737349401019500798765707800464721837360684331041082248219421355700582010756394468216780519722353786864973472169869909610550664646721106582126633091625431489253486011582925477361698397960387647115513835994821714092295 (-457322326354415201876007/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_12 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3977214776971414137343829604072479111501835537031461432122931366664750052758667345136174572426724808929175188253972143436242372872664249264778242999597842526508352182718889752689527411570097847061730326385841963932995502020594029792723083227406599 (-457653090779773629896169/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0460_13 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3973240327806241046291003522738140853777763115441216347779807785679056192577781286199344022525319438944338683084372377244936071160144103528391762426329802819747711327296365452032884251968008133131469694353522613080782259053905126818808214203244807 (-457195757827728705753831/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0460 : ChartTree 108 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0460_0)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0460_1)
            (.leaf leaf_relativeHlawka330Band3Box0460_2)))
        (.leaf leaf_relativeHlawka330Band3Box0460_3))
      (.leaf leaf_relativeHlawka330Band3Box0460_4))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0460_5)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0460_6)
              (.leaf leaf_relativeHlawka330Band3Box0460_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0460_8)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0460_9)
              (.leaf leaf_relativeHlawka330Band3Box0460_10))))
        (.leaf leaf_relativeHlawka330Band3Box0460_11))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0460_12)
        (.leaf leaf_relativeHlawka330Band3Box0460_13)))

private def supportIndex_relativeHlawka330Band3Box0460 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0460_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0460.support (supportIndex_relativeHlawka330Band3Box0460 0 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0460_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band3Box0460.support (supportIndex_relativeHlawka330Band3Box0460 64 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0460 : ∀ j, ((model_relativeHlawka330Band3Box0460.support j).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0460 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0460_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0460 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0460_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0460_0_valid : leaf_relativeHlawka330Band3Box0460_0.Valid model_relativeHlawka330Band3Box0460 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0460_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_1_valid : leaf_relativeHlawka330Band3Box0460_1.Valid model_relativeHlawka330Band3Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0460_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_2_valid : leaf_relativeHlawka330Band3Box0460_2.Valid model_relativeHlawka330Band3Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0460_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_3_valid : leaf_relativeHlawka330Band3Box0460_3.Valid model_relativeHlawka330Band3Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0460_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_4_valid : leaf_relativeHlawka330Band3Box0460_4.Valid model_relativeHlawka330Band3Box0460 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0460_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_5_valid : leaf_relativeHlawka330Band3Box0460_5.Valid model_relativeHlawka330Band3Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0460_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_6_valid : leaf_relativeHlawka330Band3Box0460_6.Valid model_relativeHlawka330Band3Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0460_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_7_valid : leaf_relativeHlawka330Band3Box0460_7.Valid model_relativeHlawka330Band3Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0460_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_8_valid : leaf_relativeHlawka330Band3Box0460_8.Valid model_relativeHlawka330Band3Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0460_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_9_valid : leaf_relativeHlawka330Band3Box0460_9.Valid model_relativeHlawka330Band3Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0460_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_10_valid : leaf_relativeHlawka330Band3Box0460_10.Valid model_relativeHlawka330Band3Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0460_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_11_valid : leaf_relativeHlawka330Band3Box0460_11.Valid model_relativeHlawka330Band3Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0460_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_12_valid : leaf_relativeHlawka330Band3Box0460_12.Valid model_relativeHlawka330Band3Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0460_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0460_13_valid : leaf_relativeHlawka330Band3Box0460_13.Valid model_relativeHlawka330Band3Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0460_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0460 : tree_relativeHlawka330Band3Box0460.Valid model_relativeHlawka330Band3Box0460 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0460_0_valid,⟨leaf_relativeHlawka330Band3Box0460_1_valid,leaf_relativeHlawka330Band3Box0460_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0460_3_valid⟩,leaf_relativeHlawka330Band3Box0460_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0460_5_valid,⟨leaf_relativeHlawka330Band3Box0460_6_valid,leaf_relativeHlawka330Band3Box0460_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0460_8_valid,⟨leaf_relativeHlawka330Band3Box0460_9_valid,leaf_relativeHlawka330Band3Box0460_10_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0460_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0460_12_valid,leaf_relativeHlawka330Band3Box0460_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0460 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0460.orders model_relativeHlawka330Band3Box0460.signs := by
    simpa only [model_relativeHlawka330Band3Box0460,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0460.orders model_relativeHlawka330Band3Box0460.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0460.orders model_relativeHlawka330Band3Box0460.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0460.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0460_0_valid
    · exact cap_relativeHlawka330Band3Box0460_1_valid
    · exact cap_relativeHlawka330Band3Box0460_2_valid
    · exact cap_relativeHlawka330Band3Box0460_3_valid
    · exact cap_relativeHlawka330Band3Box0460_4_valid
    · exact cap_relativeHlawka330Band3Box0460_5_valid
    · exact cap_relativeHlawka330Band3Box0460_6_valid
    · exact cap_relativeHlawka330Band3Box0460_7_valid
  have hExtra : model_relativeHlawka330Band3Box0460.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0460.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0460,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0460.signs i (model_relativeHlawka330Band3Box0460.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0460 p (139/40 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n64,support_relativeHlawka330Band3Box0460,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0460 valid_relativeHlawka330Band3Box0460
private def cap_relativeHlawka330Band3Box0461_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0461_4_valid : cap_relativeHlawka330Band3Box0461_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0461_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0461 : ChartReplay 64 93 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n64 (by decide) (557/397:ℚ) 24425675362502212714960456205694859321643415198434570167092781699504722392492242134996991437275433170445270049834659306350386556562084754797896409201715283376454097834244236436052012276357355021265377838826717305684433057194304078412468753291470903211602770609214421634016869781142535182617891998315657179075608081231650103448762509050994608588750210778243743612723950896349956374475698543395004735090510265183124296031410661021610732455646244729908049783964162675408317504889881323080910042821680866581429264042167457967651255201113278762316801740351098517228150934692988276996191886759269956900022564978537045373446612981097949612506659226699999317302609829455726254498703244780650931820560328904300953594539189250512930045408557669256005686061137550323222406943931353017418669281334025346771672897740434348432845383833439273122817049269280618733271100038925684081386601340438337014343927026748226329215292892273667797660137270076740218815994157920933036611344023931799324976970671161360143090345375964666344148412908270314465762440585507174028252404222022471034751143227738192647714188146046778568344827288282270265853671517473617370729756723791336777802137632954425885156095975539719790375767467236909532707046370266237473527830427900914351307838086684692700676829992072829459277833158586710304782220406051714739484384631551314168588196390588051153466671830299872310004843993451995835301156553642753863070387560640464739550823909733714630013494549825957400908846513585117010396917840166579466840459808138637869169194201945549146255019589303568600029590891964429177891324142234557857527427355018817857948487200184481866652606128391444592337056711413516056059524651421854728885263870231524156244718637791782002456813042774671354314703982554738428536870248555031559534209188536385188355140886421365792536524580936352163275342538342815490882448453360190197530290172698423702556539904056876746479936504003084540775956780616358045425040445380018780052655229263954911424704847398223843588025763434838531195628994092161703255797023570984613408554852372572296408566628701033925462773470658073454331611630124243122452212309024418909613267106393514101455857240311588043423381832041866371083093814722528085140013137522224417456178371987114849833912873593741608280411643798175296792549125874073013909293887912090310878159488957244128350021449006899759666845614166992304649191600910327592102121430287120809628259738877 j.val
  caps := ![cap_relativeHlawka330Band3Box0460_5,cap_relativeHlawka330Band3Box0460_0,cap_relativeHlawka330Band3Box0460_1,cap_relativeHlawka330Band3Box0460_3,cap_relativeHlawka330Band3Box0461_4,cap_relativeHlawka330Band3Box0460_6,cap_relativeHlawka330Band3Box0460_7,cap_relativeHlawka330Band3Box0460_2,cap_relativeHlawka330Band3Box0460_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0461_0 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3977003979155769072800138887686166741001409868801650581103084945220666245908532530482791493711015570351205359048860906041752675386340243300569788948606368494439522394032020581646827773208962716531271933893098254936201667783268741849853716241948928 (-457628842346995337508669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_1 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976523699788081570027649900250215125667711324979550274784184925557857278892869698892470012345426775572900286388147092206306313778612026000115282744123433200534395832457539867364840411198039977456820894469224001575788581679934642163442338693226754 (-1830294276627192312427839/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_2 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3971983511273369148966177580743608593271148896864909151349095875664106863147899168900460388990081722543948024441742880426335585118437379006343894989725631158016384083874081815543929233737283116494524212544637993011266066289907140640541831228575874 (-1828204555088074231215309/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_3 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3977219100762022957339163287152735751547581480837403733156557137823912521023966713571897726909680892363629383552057129409795927891925117520112134537926011508284523317467754000484148192216348289567631475957153172230203431188748398125706039954874626 (-457653591203285149771169/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_4 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3973078394033861412162953728999843082251555702098972149073773931965425835552058517886547675802512535509800603835172735261340085735635866366925739599985347103911653315085357602414130262772046342078782084967602565780049316108212722504106797336563842 (-457177124362074274608669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_5 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976225879174700763344075031383716965184783952595113458778241035267397259447038267769881114144837156402755802327314819239406041092749572760693285735328457803095700624460037928485447537503469884920845291054574261372546816582406668639290199438369025 (-3660314470972345992937911/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_6 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976648933434149141010531599604998308209885299558929056712521787834725429898418567291094159725293149397825793552433275627703573284857159478812767129429689226850409537454037720697715431854200778463436235680664888876607816395014005265634533375058177 (-14642815579051460907/3197000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_7 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976538676773624161418771101181690112809478748450906493889831906811381555524178891625846956787598636768791826291623033619886883105346587651320943341238359059990194725376069488237426443833717603653936625161681795964564465052786512512972066231861376 (-114393822256862147018397/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_8 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3975410349753241424479957374396327471806092187115291739188503416347258235648450048904825285479373562880054260182839086438872531779864573443362474005952874792760234219893535642978366797472608798469894198368192722152158596928579550188070023578775680 (-146382546167213187969/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_9 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3975777611485678040301352980287416118974895191790804611165915062056095900045472059369358953799458366791573400807637773226780320134059994644965109370921717375821131698106812409446341725382143694545292407346807058490230748798971515981389032448434439 (-457487725327943574022581/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_10 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976390521827943373671905293285165884731413385092869646456320544786219593784062597273621565150028332292200562778054883580569261977145255973750520686497937869463409364783162691154894526880428297475517111012105725714570191988667087164640933902393607 (-228779125343678574494103/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_11 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976919404769582709402813568037027729399445076147980771892425234637117547743469797485660351424961194942704445481752556116325140246878956759775688516357470434613989555622549602632172243482437678324740869715457615037268257707704048226444004619297031 (-457619101350571840547581/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0461_12 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3976399560113132505694618637258986631333900016831835214181123315737254307586565632732810258802701388329566788306260257084646040825935155241398085900718628557938262762159853125433623612466662476519603931306123985824039943717006354010889716099039362 (-457559283436739381254537/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0461 : ChartTree 93 9 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0461_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0461_1)
              (.leaf leaf_relativeHlawka330Band3Box0461_2))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0461_3)
              (.leaf leaf_relativeHlawka330Band3Box0461_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0461_5)
            (.leaf leaf_relativeHlawka330Band3Box0461_6)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0461_7)
          (.leaf leaf_relativeHlawka330Band3Box0461_8)))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0461_9)
            (.leaf leaf_relativeHlawka330Band3Box0461_10))
          (.leaf leaf_relativeHlawka330Band3Box0461_11))
        (.leaf leaf_relativeHlawka330Band3Box0461_12)))

private def supportIndex_relativeHlawka330Band3Box0461 {n : ℕ} (start : ℕ) (h : start+n≤93)
    (j : Fin n) : Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0461_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0461.support (supportIndex_relativeHlawka330Band3Box0461 0 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0461_through93 : ∀ j : Fin 29, ((model_relativeHlawka330Band3Box0461.support (supportIndex_relativeHlawka330Band3Box0461 64 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0461 : ∀ j, ((model_relativeHlawka330Band3Box0461.support j).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0461 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0461_through64 a
    rwa [hEq] at hValid
  by_cases ht93 : j.val<93
  · let a : Fin 29 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0461 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0461_through93 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0461_0_valid : leaf_relativeHlawka330Band3Box0461_0.Valid model_relativeHlawka330Band3Box0461 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0461_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_1_valid : leaf_relativeHlawka330Band3Box0461_1.Valid model_relativeHlawka330Band3Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0461_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_2_valid : leaf_relativeHlawka330Band3Box0461_2.Valid model_relativeHlawka330Band3Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0461_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_3_valid : leaf_relativeHlawka330Band3Box0461_3.Valid model_relativeHlawka330Band3Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0461_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_4_valid : leaf_relativeHlawka330Band3Box0461_4.Valid model_relativeHlawka330Band3Box0461 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0461_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_5_valid : leaf_relativeHlawka330Band3Box0461_5.Valid model_relativeHlawka330Band3Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0461_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_6_valid : leaf_relativeHlawka330Band3Box0461_6.Valid model_relativeHlawka330Band3Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0461_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_7_valid : leaf_relativeHlawka330Band3Box0461_7.Valid model_relativeHlawka330Band3Box0461 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0461_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_8_valid : leaf_relativeHlawka330Band3Box0461_8.Valid model_relativeHlawka330Band3Box0461 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0461_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_9_valid : leaf_relativeHlawka330Band3Box0461_9.Valid model_relativeHlawka330Band3Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0461_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_10_valid : leaf_relativeHlawka330Band3Box0461_10.Valid model_relativeHlawka330Band3Box0461 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0461_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_11_valid : leaf_relativeHlawka330Band3Box0461_11.Valid model_relativeHlawka330Band3Box0461 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0461_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0461_12_valid : leaf_relativeHlawka330Band3Box0461_12.Valid model_relativeHlawka330Band3Box0461 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0461_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0461 : tree_relativeHlawka330Band3Box0461.Valid model_relativeHlawka330Band3Box0461 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0461_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0461_1_valid,leaf_relativeHlawka330Band3Box0461_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0461_3_valid,leaf_relativeHlawka330Band3Box0461_4_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0461_5_valid,leaf_relativeHlawka330Band3Box0461_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0461_7_valid,leaf_relativeHlawka330Band3Box0461_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0461_9_valid,leaf_relativeHlawka330Band3Box0461_10_valid⟩,leaf_relativeHlawka330Band3Box0461_11_valid⟩,leaf_relativeHlawka330Band3Box0461_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0461 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0461.orders model_relativeHlawka330Band3Box0461.signs := by
    simpa only [model_relativeHlawka330Band3Box0461,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0461.orders model_relativeHlawka330Band3Box0461.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0461.orders model_relativeHlawka330Band3Box0461.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0461.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0460_5_valid
    · exact cap_relativeHlawka330Band3Box0460_0_valid
    · exact cap_relativeHlawka330Band3Box0460_1_valid
    · exact cap_relativeHlawka330Band3Box0460_3_valid
    · exact cap_relativeHlawka330Band3Box0461_4_valid
    · exact cap_relativeHlawka330Band3Box0460_6_valid
    · exact cap_relativeHlawka330Band3Box0460_7_valid
    · exact cap_relativeHlawka330Band3Box0460_2_valid
    · exact cap_relativeHlawka330Band3Box0460_4_valid
  have hExtra : model_relativeHlawka330Band3Box0461.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0461.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0461,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0461.signs i (model_relativeHlawka330Band3Box0461.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0461 p (139/40 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n64,support_relativeHlawka330Band3Box0461,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0461 valid_relativeHlawka330Band3Box0461
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(557/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0460 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0461 p ha hb X h he ht

#print axioms solution
