-- Prove2me | solution 1 for Hlawka320.b0r16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:07:03.25068+00:00
-- url     : https://prove2.me/submissions/d0a632f1-2690-4667-9118-745ee7b33f8e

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
private def cap_relativeHlawka320Band0Box0160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_0_valid : cap_relativeHlawka320Band0Box0160_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_1_valid : cap_relativeHlawka320Band0Box0160_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_1) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_2_valid : cap_relativeHlawka320Band0Box0160_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_3_valid : cap_relativeHlawka320Band0Box0160_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_4_valid : cap_relativeHlawka320Band0Box0160_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_4) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_5_valid : cap_relativeHlawka320Band0Box0160_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_5) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_6_valid : cap_relativeHlawka320Band0Box0160_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0160_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0160_7_valid : cap_relativeHlawka320Band0Box0160_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0160_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0160 : ChartReplay 64 129 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 2509488569278586622731450739412802973122168576089620000885381543419315544658766120902170640336264782435669586832659910472737634699950974489817741925012146222198973822412686498783955146031137730535200044928272864108413212331716644272873233383077168580860278243463930308374761190992604900938472310098638690180101639501040086148814145290493578529213751860194429803387901937206446479770463089665219469973417531178032392166482927560876135100325423000030096097622832973057567253004471349510963623186181919983603396392459989866292264859327330297192321802186452592781879307374644166742759361039910423750682316909039019328470664902785795174796147311494394399747041008069135983602809316317714000297113991744513342111492630885563869956434875316770389969360028839070398172881952086430974002600299658395398871869593353598346013107404152901236095312607535503681515857257234137184416102390980564052321569483580629085989542505912399295272035047858855753008804616968992402303773623614912239341328801586250387867045097930046717044296382408720845623410812265746656687229213495399215504061118338333164885231964429400011815136654335299145387986484250126564133516589764925101658488901331245461775134104307431147681649816386608984635556778526373024765443004139434624625710159985563050987109792607938709827437389925823941904923347400249074759915587083344481794053845973299331403252121644387928116227209005941327430845138173983963191074458265439161250567399556499906450386315338346009006638549392182888903393071653722519582150583735126712032224839795256329881408894309128814173032564421358035021434210232716197019819131182478195868302790112853568146762462520050148593721438917064283923241012118885383232606304077154428506110451791576244765646264091645544407772029182387738991337538672704573638985282222004356964725160286502835622652575069202072679183160512247730925354417887268736895626587412371478075954054865625660346241094307448796132353460354301895599461991207073329038191071008734462690844821135275211047724110991682341159725588885023018791589570970712524323838062186256400997887245635241395293629016803450771921265794281975302933588691153150586472946204072009327244726029850460534583950930423813217917812222360546475814681434553283309154716278697523124368863745430948680066647159415620901382387985724088037482586769322951346404917309223924287201373951008485406054446580443090765329801461197028813441259261578476219524829472661918858085543309112535638940889998712987101656409746227712517974981274594969918102444821608246503011924785991784681730800767840917789845948449549507796530895716834834708524137743152390192431847733077097338313761210239540164569854944594414257424396577612318703853510056347718402512319268317382828315578923877767168536667667261426677636449260944344473029095931338944854952547050477538718188185996955096644344340774868544245472821437563010847559083645258805314813908181521350453579704958253253942593876991447978445002371831286877716338685825460324572922494390665891987077051320483356657157703303798345004062450279947028918535089615192254641438563505270201479850641142068797511408353542255152348630556891094257882982557513960275488040275985416584222265114413137892696896852631071809833318161555141887374831635489080906940351145871635163356136062290358024673176988997430459399283288007639064723773816604968044809719771014812695637298034124 j.val
  caps := ![cap_relativeHlawka320Band0Box0160_0,cap_relativeHlawka320Band0Box0160_1,cap_relativeHlawka320Band0Box0160_2,cap_relativeHlawka320Band0Box0160_3,cap_relativeHlawka320Band0Box0160_4,cap_relativeHlawka320Band0Box0160_5,cap_relativeHlawka320Band0Box0160_6,cap_relativeHlawka320Band0Box0160_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0160_0 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453751915235860402782514664793258910755860247282521415469526089381818830283020481292938694667756915669579990390408427615568621627875404185701558470428622096866259766684817354934343603667717237256809003326588495896185939954171356835918306029011200 (-4972397609673399/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_1 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453386268413169290744527148312689801569822105318126497857209273312439712322888876212016835021210048832967114109709438891141096740565682789183436917290008032620140409785789248361090797788888177988062692442816529819165415718556584793194477160460416 (-248593561071355089/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_2 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453090531554298450520664470501616875331435946902529474561423707176897776304109352392644336271141581381268780979940252263772440084154193123660307730245090247519746161372102604164592225161812593491909116474476083248377844216505960575829916389146880 (-62143068712481949/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_3 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452991527168128997754370288161946763977256694488575037941094991638632847758571476442510367418497207684503987468570003636819344333717678659396176846708744578060196045628826710699888573910363891484586969502436483687403903420094730050573139450724609 (-994260567506518059/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_4 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452532632331103856393369667200296634450746559855081551888283217281166146938724206896140851054062968957626451738024066015702419139114395725625853842113811406420609645966136090951049394780177634976723412060512052700914403801157261682145978731405443 (-994128444574310697/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_5 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452035943396648601232235372845014714984502514366957258851707182838040126053463726610605655136477326788230935647892939396863419357432837427029815167086975799439031805452436089458568947167076570524221603983504026894498444603592112367479038255333507 (-993985422900619197/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_6 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453375875687549633130422137834656494968407000088395752685412802244403783554422880711860989819112040701793899759665225191205443483907065195987691998854677656125417458773507811380415937167336307336484343774196417427806979049939361424008208843788418 (-198874253886113967/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_7 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453420988972696637199322016005899211482370400754222968119115884874817862119380024508918003790861385109877119078856198728912248659635196542683783274098028703627929610148415208853403943470584349548792484795952640942038395741690022862356100751753476 (-248596065432129537/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_8 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452921695345103654091048450614154649288437033397348158740403687935362255204630596403849621417875759039575360133541068359604755234736725147169728433242792156627551353152258785564746523139631317001150063875978953833069563998218990782481943414382722 (-994240472919733947/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_9 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3453052555128349106596571859581357368090210172833686941163214402649065094669693953007595866561299181346927585760264433502242731348214317811441350122701935860264241824044940560020162049628332197059008387534961255148631548292896774084857763161899268 (-248569536462085179/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_10 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452204102385628172200917894633476386530272456499162632089780889473227903716496675323834173412494887013116212358755852295582169365992297013738645880916547796798494763646690104256748896242438654105909857984940728952278444253923599086179378962886785 (-9940338648036591/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_11 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452745331572740715855061548496759241806040146346387903500471257494930327114033065681909963872703711613480634923231422521596674772158982817742708322115791025207629492087092307120743091907483678311027674823732836497531867805612164171300895374115076 (-198837936559829841/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_12 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452431179533384999749948663460039443141307198933423615545015104377544432848378639504282811919413834414391912651950832479663107269662983903521441161729682261045098601111576689940936606694618566375160109706430770299352039397808728742965657366888704 (-994099242543991203/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_13 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452418755147117107522460132271330609072184095183257912585511594829820692140654140971419733417449160438320919360256626511143978391284042970452128502256088953028972239517059171635090228825622667179005979385545004161464519213953354079683994773213313 (-994095644727952863/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_14 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3451909719967188813398086874838899773445710750564896983303651634571475888670258996005643736588888705562545479440524378894380968191364827656164213773532532245000771651950151478401329354410470875101870063432834072650977985217909621234146447300132995 (-496974550367045877/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_15 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3451909172981629865607387755785356830355913169779175835353521399390251276920265831582235022004743194156339571385855705653625243698537428115750846126345047529802007145054790546956181869019992259672620790633794991590114614544680185578721627976917121 (-3975795737988759/1000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_16 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452519973522454479480102696995212307873422457173548075082349379585180421329921921303431258063160540745261588847782449577941876985622032632002227898527892398457509629289643615256959762678452399990110737973320374664121658737875709691352505719947392 (-994124794297505997/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_17 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452018179389448181136954132722610264358722297596761851116986775070392767607267980646946298136532062400010431436706416820070508653975905364712188353746961782354573562287144051814768280399029811812808299702658071827879605815141607848104483589140611 (-39759212354862351/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_18 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452992569045384436129263105661892347384930273862709355678761342817293030256521035671301477739724743505747174569898619936026412434488413325398645521040384066087451458338427137412090713630838634636800286692711714845198393761672926827954227850707204 (-31070653232967693/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_19 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3452651927276817067193339989700867705461631799424034972307298380847445641454565787889497469039673875689554986304203425140103285827030798687107081731037047974533237611413444956286000148038914448570976869479046887119876762133528964303879077523816708 (-994162802696982717/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0160_20 : ReplayLeaf 129 8 := (decodeReplayLeaf 16 3449354958796797848269604216690346827178855823256313079786457228680900757823214743114478558070396774657905538392778254639175051147737674966928725177617998200602953355043342069744385037051617679410192739553841601989728366191435147621022677380825350 (-7945707620934741/2000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0160 : ChartTree 129 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box0160_0)
              (.leaf leaf_relativeHlawka320Band0Box0160_1))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box0160_2)
              (.leaf leaf_relativeHlawka320Band0Box0160_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0160_4)
            (.leaf leaf_relativeHlawka320Band0Box0160_5)))
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box0160_6)
              (.leaf leaf_relativeHlawka320Band0Box0160_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box0160_8)
              (.leaf leaf_relativeHlawka320Band0Box0160_9)))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0Box0160_10)
            (.leaf leaf_relativeHlawka320Band0Box0160_11))))
      (.split 0 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0Box0160_12)
            (.leaf leaf_relativeHlawka320Band0Box0160_13))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0Box0160_14)
            (.leaf leaf_relativeHlawka320Band0Box0160_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0160_16)
            (.leaf leaf_relativeHlawka320Band0Box0160_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0160_18)
            (.leaf leaf_relativeHlawka320Band0Box0160_19)))))
    (.leaf leaf_relativeHlawka320Band0Box0160_20)

private def supportIndex_relativeHlawka320Band0Box0160 {n : ℕ} (start : ℕ) (h : start+n≤129)
    (j : Fin n) : Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box0160_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box0160.support (supportIndex_relativeHlawka320Band0Box0160 0 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0160_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box0160.support (supportIndex_relativeHlawka320Band0Box0160 64 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0160_through129 : ∀ j : Fin 1, ((model_relativeHlawka320Band0Box0160.support (supportIndex_relativeHlawka320Band0Box0160 128 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0160 : ∀ j, ((model_relativeHlawka320Band0Box0160.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0160 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0160_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0160 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0160_through128 a
    rwa [hEq] at hValid
  by_cases ht129 : j.val<129
  · let a : Fin 1 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0160 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0160_through129 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box0160_0_valid : leaf_relativeHlawka320Band0Box0160_0.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box0160_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_1_valid : leaf_relativeHlawka320Band0Box0160_1.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0160_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_2_valid : leaf_relativeHlawka320Band0Box0160_2.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box0160_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_3_valid : leaf_relativeHlawka320Band0Box0160_3.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0160_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_4_valid : leaf_relativeHlawka320Band0Box0160_4.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box0160_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_5_valid : leaf_relativeHlawka320Band0Box0160_5.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box0160_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_6_valid : leaf_relativeHlawka320Band0Box0160_6.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box0160_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_7_valid : leaf_relativeHlawka320Band0Box0160_7.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0160_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_8_valid : leaf_relativeHlawka320Band0Box0160_8.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box0160_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_9_valid : leaf_relativeHlawka320Band0Box0160_9.Valid model_relativeHlawka320Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0160_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_10_valid : leaf_relativeHlawka320Band0Box0160_10.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0Box0160_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_11_valid : leaf_relativeHlawka320Band0Box0160_11.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0Box0160_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_12_valid : leaf_relativeHlawka320Band0Box0160_12.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0Box0160_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_13_valid : leaf_relativeHlawka320Band0Box0160_13.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box0160_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_14_valid : leaf_relativeHlawka320Band0Box0160_14.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box0160_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_15_valid : leaf_relativeHlawka320Band0Box0160_15.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0Box0160_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_16_valid : leaf_relativeHlawka320Band0Box0160_16.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0Box0160_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_17_valid : leaf_relativeHlawka320Band0Box0160_17.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0Box0160_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_18_valid : leaf_relativeHlawka320Band0Box0160_18.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box0160_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_19_valid : leaf_relativeHlawka320Band0Box0160_19.Valid model_relativeHlawka320Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box0160_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0160_20_valid : leaf_relativeHlawka320Band0Box0160_20.Valid model_relativeHlawka320Band0Box0160 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0160) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0Box0160_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0160 : tree_relativeHlawka320Band0Box0160.Valid model_relativeHlawka320Band0Box0160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box0160_0_valid,leaf_relativeHlawka320Band0Box0160_1_valid⟩,⟨leaf_relativeHlawka320Band0Box0160_2_valid,leaf_relativeHlawka320Band0Box0160_3_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box0160_4_valid,leaf_relativeHlawka320Band0Box0160_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box0160_6_valid,leaf_relativeHlawka320Band0Box0160_7_valid⟩,⟨leaf_relativeHlawka320Band0Box0160_8_valid,leaf_relativeHlawka320Band0Box0160_9_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box0160_10_valid,leaf_relativeHlawka320Band0Box0160_11_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box0160_12_valid,leaf_relativeHlawka320Band0Box0160_13_valid⟩,⟨leaf_relativeHlawka320Band0Box0160_14_valid,leaf_relativeHlawka320Band0Box0160_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box0160_16_valid,leaf_relativeHlawka320Band0Box0160_17_valid⟩,⟨leaf_relativeHlawka320Band0Box0160_18_valid,leaf_relativeHlawka320Band0Box0160_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0Box0160_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0160 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0160.orders model_relativeHlawka320Band0Box0160.signs := by
    simpa only [model_relativeHlawka320Band0Box0160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0160.orders model_relativeHlawka320Band0Box0160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0160.orders model_relativeHlawka320Band0Box0160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0160.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0160_0_valid
    · exact cap_relativeHlawka320Band0Box0160_1_valid
    · exact cap_relativeHlawka320Band0Box0160_2_valid
    · exact cap_relativeHlawka320Band0Box0160_3_valid
    · exact cap_relativeHlawka320Band0Box0160_4_valid
    · exact cap_relativeHlawka320Band0Box0160_5_valid
    · exact cap_relativeHlawka320Band0Box0160_6_valid
    · exact cap_relativeHlawka320Band0Box0160_7_valid
  have hExtra : model_relativeHlawka320Band0Box0160.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0160.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0160.signs i (model_relativeHlawka320Band0Box0160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0160 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0Box0160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0160 valid_relativeHlawka320Band0Box0160
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(257/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box0160 p ha hb X h he ht

#print axioms solution
