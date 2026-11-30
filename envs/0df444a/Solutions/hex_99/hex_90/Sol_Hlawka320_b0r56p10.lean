-- Prove2me | solution 1 for Hlawka320.b0r56p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:06:28.179183+00:00
-- url     : https://prove2.me/submissions/ba547cde-72fd-47a8-958d-7bed4d4e8fcf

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

def gridExponentsRelative257d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227670295896, 10227670295899), (10456929262366, 10456929262369), (10687763661790, 10687763661793),
  (10920160563473, 10920160563476), (11154107332103, 11154107332106), (11389591616807, 11389591616810), (11626601340758, 11626601340761),
  (11865124691313, 11865124691316), (12105150110631, 12105150110634), (12346666286746, 12346666286749), (12589662145081, 12589662145084),
  (12834126840351, 12834126840354), (13080049748858, 13080049748861), (13327420461130, 13327420461133), (13576228774905, 13576228774908),
  (13826464688428, 13826464688431), (14078118394044, 14078118394047), (14331180272075, 14331180272078), (14585640884965, 14585640884968),
  (14841490971669, 14841490971672), (15098721442285, 15098721442288), (15357323372911, 15357323372914), (15617288000712, 15617288000715),
  (15878606719191, 15878606719194), (16141271073649, 16141271073652), (16405272756826, 16405272756829), (16670603604723, 16670603604726),
  (16937255592570, 16937255592573), (17205220830968, 17205220830971), (17474491562169, 17474491562172), (17745060156495, 17745060156498),
  (18016919108899, 18016919108902), (18290061035648, 18290061035651), (18564478671125, 18564478671128), (18840164864756, 18840164864759),
  (19117112578037, 19117112578040), (19395314881677, 19395314881680), (19674764952832, 19674764952835), (19955456072440, 19955456072443),
  (20237381622652, 20237381622655), (20520535084343, 20520535084346), (20804910034711, 20804910034714), (21090500144957, 21090500144960),
  (21377299178043, 21377299178046), (21665300986521, 21665300986524), (21954499510436, 21954499510439), (22244888775291, 22244888775294),
  (22536462890085, 22536462890088), (22829216045408, 22829216045411), (23123142511599, 23123142511602), (23418236636958, 23418236636961),
  (23714492846013, 23714492846016), (24011905637850, 24011905637853), (24310469584477, 24310469584480), (24610179329252, 24610179329255),
  (24911029585349, 24911029585352), (25213015134277, 25213015134280), (25516130824434, 25516130824437), (25820371569707, 25820371569710),
  (26125732348118, 26125732348121), (26432208200497, 26432208200500), (26739794229205, 26739794229208), (27048485596884, 27048485596887),
  (27358277525247, 27358277525250)
]

def supportGridRelative257d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative257d80n64[i.val]!⟩

theorem supportGridValidRelative257d80n64 : supportGridRelative257d80n64.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_0_valid : cap_relativeHlawka320Band0BoxCap560100_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_1_valid : cap_relativeHlawka320Band0BoxCap560100_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_2_valid : cap_relativeHlawka320Band0BoxCap560100_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_3_valid : cap_relativeHlawka320Band0BoxCap560100_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_4_valid : cap_relativeHlawka320Band0BoxCap560100_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_5_valid : cap_relativeHlawka320Band0BoxCap560100_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_5) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_6_valid : cap_relativeHlawka320Band0BoxCap560100_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_6) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560100_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560100_7_valid : cap_relativeHlawka320Band0BoxCap560100_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560100_7) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560100 : ChartReplay 64 80 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 7303827961715184876524048572794253300408287398891813934417709619982891886838874986065461475753139605425163833222805821535308971122505971808037177394377954612093300299639481955689436341847895814483970559313091112293634561735089499103600353645546266553461142708506003695182930218319196086046424808880137552850114357333524093940640253549442717687271664345911893711831164834531725907254898275076545909967248408421432934356979571171346587281624066737052494328213897245468806256511251426014981004584902367245560633934380348194400516825905334094972316728781819470611129040273796923138135452054588142240525985525623425148492971526765355330052152122601720544136702376370022996119468891051386873014382099463368444281051297425437586729006166879454505614350295297194937783638276039139542836997184676483600117674794161991153998315928085996325480049734252400995462331059656452379310892313376151473385568273167233563726573713164094943119624674746983083080953998381241739629763797558349285597703752583780821915343376539787190762437345720102035425779350018731050304954158625607428732645186091254470355059553055820510345143580195793791972265233493997443809774331073573849474376347424764022801966580271912327138313777034051233831019271281568666668832286001991950561830286828495551536970337658228098363717928202275309226040805178890135844743121996571956302109262856316700717529014323955567115654602713295012816256689189552939975046741563855850788598009660511396449330619795452382577621361973464329600674721478679884265096650941756648524702761225504392923252622326827281628492885315352413892492309998902405368950325267874401648589214615032003388961943042424595252541565479535990672425930465681049835953290100177465686865656011632493683863825425706928526978697093874995272652967172578470572449476983238302543723183672946054991608280223831869915798102140348625844859428050285667943691737578459604681337773176103641872114078244432201216414050453448786387833522927606692084773847464028009554370878992872759358322401828273601667815509873198304335690916250689091363454356111520150103977304234880177 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560100_0,cap_relativeHlawka320Band0BoxCap560100_1,cap_relativeHlawka320Band0BoxCap560100_2,cap_relativeHlawka320Band0BoxCap560100_3,cap_relativeHlawka320Band0BoxCap560100_4,cap_relativeHlawka320Band0BoxCap560100_5,cap_relativeHlawka320Band0BoxCap560100_6,cap_relativeHlawka320Band0BoxCap560100_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560100_0 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3453610167835298251361273389419584354664640630506900913414775994543287170855554996835495432798335374780691102809998424271317493052513548505528179970865860452718928630154866079647329061715421984993960490523616106022401423565672187036779630208675969 (-248609684663565393/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_1 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3451219137675552493459163140720429790196901505736223069062838864848733283851310693277193884666590028082152448139169499440507377906222914981022261328357085466009509522461725355239707419518331052958123800585221503687052131001531843789436773481439361 (-993750239499674937/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_2 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3430247216453821159574937484463613923730292126567706493948502979983637989576875287625941872115331581543948478394954333809692652960180524492427024249488555339858662592484452247152650082852082496475581042218372153854583312219011599543178894463873153 (-493855769481499917/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_3 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3453317035669565743530698217705566144508145020340481951022254622514844770100493194136280070261759215570374714981823273411681960102536948899521943476631338509182186796622612105828879845725737445498064804323189841676932414597548084800133940660809857 (-994354307673314997/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_4 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3431310556380414501091554195943003653852566740834699394091467711879563157403762483583367898649637152811633496854494434818622017554889108120275352261643766695555278778666783304739759019085044199634163703235581392449930161330602095731334622128496769 (-39520708721508357/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_5 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3453355454893348673967693635826949227947342358632257984366844241476239715669253608527846792716498697120490975036921608862779817471796637015398675371089236564048060392911926269670751295258799355145539961371099400858389437717156356916622760295989510 (-994365399873520413/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_6 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3441806427848669934052578144593036039966466701253844347317392443236518603424568044561271009631478416833792503040988518296294086883743033820125827033910984536877102955345575493639063924362638988516480685149261100096501367157865115505345619724796166 (-123879989433241911/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_7 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3452952743287306542122875858563616296176254727584069381307461135160471868903410090504489054923104152878755599389499476897495839842180988769991072132968459431308498686154468046653083075307721460909660386939871114583823258387680393680898919311802630 (-994249411385392203/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_8 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3452809875868696317111094756097860144663401753669577833659491478275222673191585952154524704627156164551450008006733771457127629846435717187473149769735260489391660450695857509109842626727141827419845906035571034551918580160722703794601609349116034 (-994208280452272257/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_9 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3444221212809833303718107516084954942460250182173086196218815570468488108811951962968731791862353457364663201956565764259131223802395718302809735604631822513925836359481710485058489547880175137246215764832383358603643627608774771302926205233856775 (-123966905277522501/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_10 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3449387074663186701376226745100978798229845195705706621007935757182415576562774677962934269622739216240058026899669578177608985241150591111832788532508157249035499753080543949517537518894489048011992407635791307631979079420218744356651886833238277 (-993222722883391809/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_11 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3451823582765120211345301936976661100493984696642166654629160169443831600701638700427285571807925063156009534124924832084885772738601685726340748251363284262923952716727348943912984857246305415547810593978100488160587779030226545624398606436598022 (-993924269820236109/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_12 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3451823582765120211345307720557248534925986874150253407028911904810667537887531454603795528866410456291416296183656428468716294639738281059421681850339900550577339407134294971532873320521577631091619625795486951500076672931652353016996446543216902 (-496962136451882259/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_13 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3447120366506910367224197629267754241543850976537444645542508773885416478292916462737860518067161646529748065670048979288410092038384169499154079167897044941883175537792662139946768558058191786186307352322284309085454661815628187558120861517676806 (-992570051054134143/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_14 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3453796872239419473050850011272863621177893742621654571406345751490585391055638012895055340030610866604186371137992725308357856862019598428715925442451954719099931219411657569294218479398778486472929148098706464900503226186568445534687943805182082 (-994492462438343457/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560100_15 : ReplayLeaf 80 8 := (decodeReplayLeaf 16 3451359660870338894349881171762700767681419131164310214704584075732127223979837199305844136676359302017391815352540065829307687714801722036389083956682764453369938580258540320621235764428444358798761076532508180715372572377346131585055041532920069 (-496895351149775667/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560100 : ChartTree 80 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560100_0)
          (.leaf leaf_relativeHlawka320Band0BoxCap560100_1))
        (.leaf leaf_relativeHlawka320Band0BoxCap560100_2))
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560100_3)
        (.leaf leaf_relativeHlawka320Band0BoxCap560100_4)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560100_5)
              (.leaf leaf_relativeHlawka320Band0BoxCap560100_6))
            (.leaf leaf_relativeHlawka320Band0BoxCap560100_7))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560100_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560100_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560100_10))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560100_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560100_12))
            (.leaf leaf_relativeHlawka320Band0BoxCap560100_13))
          (.leaf leaf_relativeHlawka320Band0BoxCap560100_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap560100_15)))

private def supportIndex_relativeHlawka320Band0BoxCap560100 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560100_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560100.support (supportIndex_relativeHlawka320Band0BoxCap560100 0 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560100_through80 : ∀ j : Fin 16, ((model_relativeHlawka320Band0BoxCap560100.support (supportIndex_relativeHlawka320Band0BoxCap560100 64 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560100 : ∀ j, ((model_relativeHlawka320Band0BoxCap560100.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560100 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560100_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560100 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560100_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560100_0_valid : leaf_relativeHlawka320Band0BoxCap560100_0.Valid model_relativeHlawka320Band0BoxCap560100 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560100_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_1_valid : leaf_relativeHlawka320Band0BoxCap560100_1.Valid model_relativeHlawka320Band0BoxCap560100 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560100_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_2_valid : leaf_relativeHlawka320Band0BoxCap560100_2.Valid model_relativeHlawka320Band0BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560100_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_3_valid : leaf_relativeHlawka320Band0BoxCap560100_3.Valid model_relativeHlawka320Band0BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560100_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_4_valid : leaf_relativeHlawka320Band0BoxCap560100_4.Valid model_relativeHlawka320Band0BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560100_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_5_valid : leaf_relativeHlawka320Band0BoxCap560100_5.Valid model_relativeHlawka320Band0BoxCap560100 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560100_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_6_valid : leaf_relativeHlawka320Band0BoxCap560100_6.Valid model_relativeHlawka320Band0BoxCap560100 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560100_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_7_valid : leaf_relativeHlawka320Band0BoxCap560100_7.Valid model_relativeHlawka320Band0BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560100_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_8_valid : leaf_relativeHlawka320Band0BoxCap560100_8.Valid model_relativeHlawka320Band0BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560100_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_9_valid : leaf_relativeHlawka320Band0BoxCap560100_9.Valid model_relativeHlawka320Band0BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560100_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_10_valid : leaf_relativeHlawka320Band0BoxCap560100_10.Valid model_relativeHlawka320Band0BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560100_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_11_valid : leaf_relativeHlawka320Band0BoxCap560100_11.Valid model_relativeHlawka320Band0BoxCap560100 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560100_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_12_valid : leaf_relativeHlawka320Band0BoxCap560100_12.Valid model_relativeHlawka320Band0BoxCap560100 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560100_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_13_valid : leaf_relativeHlawka320Band0BoxCap560100_13.Valid model_relativeHlawka320Band0BoxCap560100 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560100_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_14_valid : leaf_relativeHlawka320Band0BoxCap560100_14.Valid model_relativeHlawka320Band0BoxCap560100 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560100_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560100_15_valid : leaf_relativeHlawka320Band0BoxCap560100_15.Valid model_relativeHlawka320Band0BoxCap560100 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560100_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560100 : tree_relativeHlawka320Band0BoxCap560100.Valid model_relativeHlawka320Band0BoxCap560100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560100_0_valid,leaf_relativeHlawka320Band0BoxCap560100_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560100_2_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560100_3_valid,leaf_relativeHlawka320Band0BoxCap560100_4_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560100_5_valid,leaf_relativeHlawka320Band0BoxCap560100_6_valid⟩,leaf_relativeHlawka320Band0BoxCap560100_7_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560100_8_valid,leaf_relativeHlawka320Band0BoxCap560100_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560100_10_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560100_11_valid,leaf_relativeHlawka320Band0BoxCap560100_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560100_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560100_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560100_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560100 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560100.orders model_relativeHlawka320Band0BoxCap560100.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560100.orders model_relativeHlawka320Band0BoxCap560100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560100.orders model_relativeHlawka320Band0BoxCap560100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560100.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560100.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560100.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560100.signs i (model_relativeHlawka320Band0BoxCap560100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560100 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0BoxCap560100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560100 valid_relativeHlawka320Band0BoxCap560100
private def cap_relativeHlawka320Band0BoxCap560101_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(17527/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560101_1_valid : cap_relativeHlawka320Band0BoxCap560101_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560101_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560101_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(80493/25000000:ℚ),(286949/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560101_2_valid : cap_relativeHlawka320Band0BoxCap560101_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560101_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(175277459/1250000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560101_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17527/25000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560101_3_valid : cap_relativeHlawka320Band0BoxCap560101_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560101_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560101_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(286949/50000000:ℚ),(80493/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560101_5_valid : cap_relativeHlawka320Band0BoxCap560101_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560101_5) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560101_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560101_12_valid : cap_relativeHlawka320Band0BoxCap560101_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560101_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560101 : ChartReplay 64 132 13 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 503354844429860423697402334172022499961920517283770415082277924779250989672327215180118608056886997348634649792092540686365934581986921368833662117020036158978097518296590680435179823185846979615251783394307328084245953987719498434962017842998302995466624750593933723067931327860168955513179053438652571535666156931366824201361421248020758025462059395567512818054079052098288836435855999669548938251401041368465419448185691635409244789051774569418295563602958951856225041103244267384312011021180441354488314007072644980662433759212451835140071015491470793438021603967723503576350866172955546964637812027513847357626097178079953096892560492828755345756851986273657889062750611103461509780129575337285852977406713958267386932596325247480814246654921206407348212502335951313245418759093943940656102584471000083303297656956336327193809912536998904016189135455354641762710277354548016951964112034661050060848332134845047839001955956628923732367524884649596324014289336671660350956708290574262453522013787410866918031407748524878260615772642590281704426529065245361335737945613533275879970592801709879232145248531861767116294041658633662855406636174567186851896571676343902531566823720963411842617210387343704227277186015652323384369959784674215618432103587292052241160743446696693940013254999271975295809728654458517747982526917131164639354872484324709910648060174584567899241234604009773480408087850319321800674011405233912313456918231517786027429784608048332349553457403103311181184950662887196953652548155412896829428026029618946911495947106913734503290335919511942933947155909454274816703251574639914755030927263391254247850055426130377304530377846951938048781579031108323504414883647078285866281189941677079526542586374265034154738985681594523754310487283099248806470718875544039674441257887002596672593398878711392204657773657029900285703930935560669180771222031071674198066965411484599413993614356159889825694154406985496309587751925101155368817156466722125262371873516252423178831502036761311968067785215811226762299709184300874416851057594319428263067090302248654302341813133619290168131569673230211674963520546096997270027132338986641412276767893270347697593828815933338115451679580625694229657786857813371555585639135714447947036482845798559395668862001362041706184537616806044597324062759152914217206135277092548399782589165434264476228863908273880440106367888795385348848582942380772051648573140626677319011654074212918128863969683218213269080540833904857751030230269207484149761178055603344404427751365018059201900859421884665745418497387453220707610119181857205132767652218734768015750037802740329884271665571703339795267991921442385184402942259768950194718802758092456718159038557324561945275580689034863448225423366592497691475001168713301739539374320100014826751538703474072639023231600313710708936515375365623823208278823277575549631738383872865271441934313531342363868365111015212888087224704281418798302353032860205817636207608872863145113228891912890202352541203535137800177190003638920966131068372101198952747096250578014728658418035995005491668768867064604181299344470122847489888037728317342707635866719282371494652871204592832877108622662046316956772735787804265253614441320644852502615356315878630732285115385110419335304294626567950003422449283910283515274876186242406755217923944700473506765824009930915117191028672587563663530950663378446434473744268664528697135696631267913092638228521714315 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560100_1,cap_relativeHlawka320Band0BoxCap560101_1,cap_relativeHlawka320Band0BoxCap560101_2,cap_relativeHlawka320Band0BoxCap560101_3,cap_relativeHlawka320Band0BoxCap560100_3,cap_relativeHlawka320Band0BoxCap560101_5,cap_relativeHlawka320Band0BoxCap560100_6,cap_relativeHlawka320Band0BoxCap560100_2,cap_relativeHlawka320Band0BoxCap560100_0,cap_relativeHlawka320Band0BoxCap560100_7,cap_relativeHlawka320Band0BoxCap560100_5,cap_relativeHlawka320Band0BoxCap560100_4,cap_relativeHlawka320Band0BoxCap560101_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560101_0 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453624988539253012139617703541771605126746297861925180628135992583495547998308434027792233504709173618705696923147684214098280125492085521747614739854134246069761446786045491097194645145286456690018432190031090410074798912775977307561460757102848 (-497221504839214789/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_1 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453925153376458051017033688788580148760883131193081137904439700394178284152568270690877135457175810848250604548700575453247326849744780031124681302299999889817855965797183193349510177842608504131208031971235189603828634241312403134302488971903233 (-994529411649684103/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_2 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452191886374811404127411176322517657756284333441626044806590330598811356476201268384921613735118816629467202297540399548076472417549752303156541455225456798337768255219986986442774054595438665866790555393663072356303336882281119355539734907637890 (-994030325996416303/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_3 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453075580615687917773473717574852809384030845949809801022464738628415742970190829243909350442850228440322370427932358542827260838381934511792132431803570107300600181328382815100569832330682264060374469681366347686859849940494153198309235514605824 (-124285600455756209/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_4 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453843053448753562108675093774247949226382961835171481874636833156389546917588229206611428507484347179985262457255516212857984571408247154143112091738329604135556029501266887486168878993663239556715874652852253075397866786041062146164228224647424 (-198901152248334551/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_5 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453177372023514162856193791994394297252960831589850262637715839459394061095627548471065640458071941994781214866442275081833384443643452837717676459230058287803158647688132564342166250978927714192931329167160716187834133067491979736585305944281216 (-994314095388165903/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_6 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453127856806963833135004171707889511876519539097869286911623976524388755858697166707909954991846350083207776703799574511975640280214360860265407137335665980952803993483850842135241332603523776680371006695172885564598384466925810577468078459740288 (-497149912216944481/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_7 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453927211084036934353274520419401965655371685537665912951931776374600728739489566906221174763264638690499564610300991607670987486295458855320472944060100736523366500456826157770761886112027195884040534876247865783080503522557851802509502283710727 (-497264994281808917/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_8 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453307971337445942309326432854447126683709585337239823609581648270307952638461415174863687609383532420318705953002678329186655677056608389328019909630033848310268089477780461487315879183828413883984869840626309702325041500182862688777884345762048 (-994351710234603369/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_9 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453843027401822183671738552069239458000921442315085762808425573798719697196084758337558139585946962742671496632744109509837040345468002141738891129787595906471612475033642215557764635361816226735088133842052198296131616727581597888160436442562816 (-994505758576812813/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_10 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453301824261640680844550146734227950928141487556378967242777951811498263230898235069538146014249412766708046810959836764568479439069751349248079685542137999970266032885971110240158995310510127650711865337176983668100477713684520224163454455054592 (-497174962261034101/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_11 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453916609982965551387902059694651086982549539336492370997446707857176588937704877981361496995576042547960153555903946406975374627167362684993881433318998479892231740692027547338190805353144207261856381408720598212704667692473300888830282386047232 (-99452694452655163/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_12 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453173569171533248176925441457446029338872599811208409122369351518274900894153341261773161666813857954745756645757667345047229810395068895401705114261614751328493353011296768933687774436872528140286399893089332618885835609356932645732883127525504 (-124289125144106193/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_13 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453387831229052015768270268124147798484699003198314578481825002993997517597046682538824921743548592958378669424703504677285894502559695289762467603302948823033260165212081425247713801085910737125014406227966049834893913024837261361622378564882560 (-994374695121220187/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_14 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3451774458252540857482406044482213857627540100142823543021644127310601942287124931208562384595871942323209119392176703286987754490088128616572640483642013607033111587952278329868236128389853723084116704832542815198487980702872980572318481567645959 (-248477534729583789/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_15 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452837746085271037528506065035927379653739005531951659035013611449645275591404175596780668284604942961246891126405255197060527414067437842899650660142390237178909572915529529831794118715780515813889055207556878569805566604743801089608002864611591 (-198843261275543943/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_16 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452595822186628218666619228089004110432251309930813897173574784614474033227047476671255593681402969564252316123201469719337088052211569901177284215945731058032744057201904222660460908522822454133364310216138029060869103718162587418280581697044736 (-198829324390999557/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_17 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452258019533581235833300838590486125072165716762637592015498139532543633090899950540154466655408922385549642108429162014498399813388551565617285009019985150243380779451455948626666300191118918646117034350993224408025563879043892418707260613263616 (-497024687004064737/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_18 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453760719098666322952266858846901130105872764535845792250777375985834189601466899559347952724113935829461843558767302872714238667310633641392695526358215589427753056509042827539803142047337000703880587068859410794524590423365933548998794807316608 (-497241027596533489/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_19 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452420500291519932979511344138510434906282786430962789649510568958282940581275206106502309081230533176345574845519966056968674790808656066854786876475377237247423438236847228644151644586940815796755123670437588616184953885992371308880773981602048 (-497048083519656883/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_20 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3451567150725699877904470629851737909803674916842801960146432862184110281429929520162403181676876765043389818690596542642822421386433930308326363331298648068054796451543086318711225398837800700727547239459478057006809815712054070260389941123137664 (-248462608993739787/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_21 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453291092925912552522139655066414759572537898689799218913393671177163918485522065053095191266744368687895696535290830764800440904126588037082552389147383525857032269880095565559043156630620006843476589162489230370265537953480683970935762998460672 (-994346824810563699/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_22 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452815684334393678232010484066123053600407823835165152876172201892665611377135531308240111581903449615719008619202219578610898213782251371697858281213569704843092496804954496619936362689912804977231405349885531894081341346611527416086330298007814 (-497104982165088967/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560101_23 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453898976210422458108671045731910851457262123221649059924428612973183821816201530393041743620044822961126344765143794946975763094482863789711213265380207741697523401045722661579175258194039445718060942362745070133260024174058161437724410027368578 (-994521872136599781/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560101 : ChartTree 132 13 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.split 1 true
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_0)
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap560101_1)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560101_2)))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_3)
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_4)))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560101_5)
              (.leaf leaf_relativeHlawka320Band0BoxCap560101_6)))
          (.leaf leaf_relativeHlawka320Band0BoxCap560101_7))
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.split 1 true
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_8)
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_9))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_10)
                (.leaf leaf_relativeHlawka320Band0BoxCap560101_11)))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560101_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560101_13)))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_15))))
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_16)
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_17))
          (.leaf leaf_relativeHlawka320Band0BoxCap560101_18))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_19)
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_20))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_21)
            (.leaf leaf_relativeHlawka320Band0BoxCap560101_22)))))
    (.leaf leaf_relativeHlawka320Band0BoxCap560101_23)

private def supportIndex_relativeHlawka320Band0BoxCap560101 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560101_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560101.support (supportIndex_relativeHlawka320Band0BoxCap560101 0 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560101_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560101.support (supportIndex_relativeHlawka320Band0BoxCap560101 64 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560101_through132 : ∀ j : Fin 4, ((model_relativeHlawka320Band0BoxCap560101.support (supportIndex_relativeHlawka320Band0BoxCap560101 128 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560101 : ∀ j, ((model_relativeHlawka320Band0BoxCap560101.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560101 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560101_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560101 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560101_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560101 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560101_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560101_0_valid : leaf_relativeHlawka320Band0BoxCap560101_0.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560101_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_1_valid : leaf_relativeHlawka320Band0BoxCap560101_1.Valid model_relativeHlawka320Band0BoxCap560101 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560101_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_2_valid : leaf_relativeHlawka320Band0BoxCap560101_2.Valid model_relativeHlawka320Band0BoxCap560101 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560101_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_3_valid : leaf_relativeHlawka320Band0BoxCap560101_3.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560101_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_4_valid : leaf_relativeHlawka320Band0BoxCap560101_4.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560101_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_5_valid : leaf_relativeHlawka320Band0BoxCap560101_5.Valid model_relativeHlawka320Band0BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560101_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_6_valid : leaf_relativeHlawka320Band0BoxCap560101_6.Valid model_relativeHlawka320Band0BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560101_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_7_valid : leaf_relativeHlawka320Band0BoxCap560101_7.Valid model_relativeHlawka320Band0BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560101_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_8_valid : leaf_relativeHlawka320Band0BoxCap560101_8.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560101_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_9_valid : leaf_relativeHlawka320Band0BoxCap560101_9.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560101_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_10_valid : leaf_relativeHlawka320Band0BoxCap560101_10.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560101_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_11_valid : leaf_relativeHlawka320Band0BoxCap560101_11.Valid model_relativeHlawka320Band0BoxCap560101 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560101_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_12_valid : leaf_relativeHlawka320Band0BoxCap560101_12.Valid model_relativeHlawka320Band0BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560101_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_13_valid : leaf_relativeHlawka320Band0BoxCap560101_13.Valid model_relativeHlawka320Band0BoxCap560101 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560101_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_14_valid : leaf_relativeHlawka320Band0BoxCap560101_14.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560101_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_15_valid : leaf_relativeHlawka320Band0BoxCap560101_15.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560101_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_16_valid : leaf_relativeHlawka320Band0BoxCap560101_16.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560101_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_17_valid : leaf_relativeHlawka320Band0BoxCap560101_17.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560101_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_18_valid : leaf_relativeHlawka320Band0BoxCap560101_18.Valid model_relativeHlawka320Band0BoxCap560101 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560101_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_19_valid : leaf_relativeHlawka320Band0BoxCap560101_19.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560101_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_20_valid : leaf_relativeHlawka320Band0BoxCap560101_20.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560101_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_21_valid : leaf_relativeHlawka320Band0BoxCap560101_21.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560101_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_22_valid : leaf_relativeHlawka320Band0BoxCap560101_22.Valid model_relativeHlawka320Band0BoxCap560101 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560101_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560101_23_valid : leaf_relativeHlawka320Band0BoxCap560101_23.Valid model_relativeHlawka320Band0BoxCap560101 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560101) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560101_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560101 : tree_relativeHlawka320Band0BoxCap560101.Valid model_relativeHlawka320Band0BoxCap560101 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560101_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560101_1_valid,leaf_relativeHlawka320Band0BoxCap560101_2_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_3_valid,leaf_relativeHlawka320Band0BoxCap560101_4_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_5_valid,leaf_relativeHlawka320Band0BoxCap560101_6_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560101_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560101_8_valid,leaf_relativeHlawka320Band0BoxCap560101_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_10_valid,leaf_relativeHlawka320Band0BoxCap560101_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_12_valid,leaf_relativeHlawka320Band0BoxCap560101_13_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_14_valid,leaf_relativeHlawka320Band0BoxCap560101_15_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560101_16_valid,leaf_relativeHlawka320Band0BoxCap560101_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560101_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560101_19_valid,leaf_relativeHlawka320Band0BoxCap560101_20_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560101_21_valid,leaf_relativeHlawka320Band0BoxCap560101_22_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560101_23_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560101 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560101.orders model_relativeHlawka320Band0BoxCap560101.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560101,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560101.orders model_relativeHlawka320Band0BoxCap560101.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560101.orders model_relativeHlawka320Band0BoxCap560101.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560101.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560100_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_12_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560101.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560101.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560101,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560101.signs i (model_relativeHlawka320Band0BoxCap560101.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560101 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0BoxCap560101,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560101 valid_relativeHlawka320Band0BoxCap560101
private def model_relativeHlawka320Band0BoxCap560102 : ChartReplay 64 41 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 162504427927634349769983421962288362944212008670510316476970286606009144622658464993739529972706432052087155753973618844638742277770398192337002701651400166160631776758979550857032014867674032950649680215902331668854178698582471704472597412424006402477883372971857415834148546540475393934356227176346502684283371054626265475018090945378726658917183235509816337077570457701436210353206138343089589088630072713390280647199439201926547648746126649025676390060165589750753888805007872156904009512396793801554950017070659506544307951089278943118991123424524195421531652342572453908663964579948362222245492696574774968750107968096428605397084848097317362359240715603341871916536957238532338967886380925670647841588037542714302657254821265640469961126883314868493240684398196832180881592910180932541805500019602107269097589411106785265087874196598158073048058720976483829883149224645106291670159854159728416663213180714570364650891508799127372843523608476707018256422880319922538634378945291636979421598727335026997553732035685665768394260042593561841378680769418975320 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560100_0,cap_relativeHlawka320Band0BoxCap560100_2,cap_relativeHlawka320Band0BoxCap560100_5,cap_relativeHlawka320Band0BoxCap560100_4,cap_relativeHlawka320Band0BoxCap560101_12,cap_relativeHlawka320Band0BoxCap560100_6,cap_relativeHlawka320Band0BoxCap560100_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560102_0 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3453821903340473559212970603504066230688447454592489327177644721455918498135813436130743021131515255212842879612975154869168157175678168715943440399267842042594117384969359340990395404213958994751847288622666408132969606051876502612973096752382081 (-39779987849525811/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_1 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3440556227236367180964030645399831633167588816119032729953650975023955637386311130579201746424016062793640699777875669124050870607810735381034459673351104577551354292404311351021091954360116001414784781015560121784892214934679688033928825369493633 (-990679941375755859/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_2 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3452623978919448328802384576643310500283217026028454799317416068863988989442512628733224377234758131251971152965881028766545603911414179176841578550500375189827627555749141672616971196644376241053156640123571251597419167287851817645343898185760897 (-2485386888768267/625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_3 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3451650917657012903062010852711776384184223615311197340171576395910309989944391500014251636935332520057734651906669464499502967175717862306198682210805679846792717653886957699529598007841770146071495492166927633135928585268513331966203307272515712 (-248468639343906657/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_4 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3452276148197820514747369871776702590788946792569818636165201461516985328261582265164224258166969113263563643592691765792951278601038405038187938944967094707053928205324837290112233200749663795049933671670238320772816285900578273671140851621495046 (-994054576757596227/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_5 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3443966447774020952326108656125129188924661924536556293620460402296958819595757638150087395711196051679959729600814383811387030148026668378526755446424330145363198772209582076891214479106787930490855744329010073756019959744244014600712421808734466 (-991661881661423457/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560102_6 : ReplayLeaf 41 7 := (decodeReplayLeaf 16 3453917183015456554323904833111125325061654846528475780367801783407615033377098279301157291648049507370084879369183746208313569815666191962666716377984193274358074554594430646993556186866754295646801648630952998054530825456984068161739413711945986 (-19890542810954619/5000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560102 : ChartTree 41 7 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560102_0)
        (.leaf leaf_relativeHlawka320Band0BoxCap560102_1))
      (.leaf leaf_relativeHlawka320Band0BoxCap560102_2))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560102_3)
          (.leaf leaf_relativeHlawka320Band0BoxCap560102_4))
        (.leaf leaf_relativeHlawka320Band0BoxCap560102_5))
      (.leaf leaf_relativeHlawka320Band0BoxCap560102_6))

private theorem support_relativeHlawka320Band0BoxCap560102 : ∀ j, ((model_relativeHlawka320Band0BoxCap560102.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0BoxCap560102_0_valid : leaf_relativeHlawka320Band0BoxCap560102_0.Valid model_relativeHlawka320Band0BoxCap560102 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560102_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_1_valid : leaf_relativeHlawka320Band0BoxCap560102_1.Valid model_relativeHlawka320Band0BoxCap560102 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560102_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_2_valid : leaf_relativeHlawka320Band0BoxCap560102_2.Valid model_relativeHlawka320Band0BoxCap560102 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560102_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_3_valid : leaf_relativeHlawka320Band0BoxCap560102_3.Valid model_relativeHlawka320Band0BoxCap560102 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560102_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_4_valid : leaf_relativeHlawka320Band0BoxCap560102_4.Valid model_relativeHlawka320Band0BoxCap560102 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560102_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_5_valid : leaf_relativeHlawka320Band0BoxCap560102_5.Valid model_relativeHlawka320Band0BoxCap560102 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560102_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560102_6_valid : leaf_relativeHlawka320Band0BoxCap560102_6.Valid model_relativeHlawka320Band0BoxCap560102 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560102) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560102_6 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560102 : tree_relativeHlawka320Band0BoxCap560102.Valid model_relativeHlawka320Band0BoxCap560102 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560102_0_valid,leaf_relativeHlawka320Band0BoxCap560102_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560102_2_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560102_3_valid,leaf_relativeHlawka320Band0BoxCap560102_4_valid⟩,leaf_relativeHlawka320Band0BoxCap560102_5_valid⟩,leaf_relativeHlawka320Band0BoxCap560102_6_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560102 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560102.orders model_relativeHlawka320Band0BoxCap560102.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560102,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560102.orders model_relativeHlawka320Band0BoxCap560102.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560102.orders model_relativeHlawka320Band0BoxCap560102.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560102.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560100_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560101_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560100_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560102.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560102.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560102,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560102.signs i (model_relativeHlawka320Band0BoxCap560102.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560102 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0BoxCap560102,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560102 valid_relativeHlawka320Band0BoxCap560102
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(257/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560100 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560101 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560102 p ha hb X h he ht

#print axioms solution
