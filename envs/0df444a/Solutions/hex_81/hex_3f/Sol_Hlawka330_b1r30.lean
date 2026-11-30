-- Prove2me | solution 1 for Hlawka330.b1r30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:24:38.402484+00:00
-- url     : https://prove2.me/submissions/a6266bbb-9478-46ea-9f17-ac3afadaeb21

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

def gridExponentsRelative27d8n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111202060639, 10111202060642), (10222767677772, 10222767677775), (10334695229665, 10334695229668),
  (10446983114162, 10446983114165), (10559629748302, 10559629748305), (10672633567948, 10672633567951), (10785993027425, 10785993027428),
  (10899706599161, 10899706599164), (11013772773350, 11013772773353), (11128190057612, 11128190057615), (11242956976671, 11242956976674),
  (11358072072033, 11358072072036), (11473533901679, 11473533901682), (11589341039764, 11589341039767), (11705492076319, 11705492076322),
  (11821985616969, 11821985616972), (11938820282648, 11938820282651), (12055994709334, 12055994709337), (12173507547772, 12173507547775),
  (12291357463227, 12291357463230), (12409543135219, 12409543135222), (12528063257285, 12528063257288), (12646916536731, 12646916536734),
  (12766101694402, 12766101694405), (12885617464448, 12885617464451), (13005462594100, 13005462594103), (13125635843453, 13125635843456),
  (13246135985249, 13246135985252), (13366961804670, 13366961804673), (13488112099129, 13488112099132), (13609585678077, 13609585678080),
  (13731381362802, 13731381362805), (13853497986239, 13853497986242), (13975934392784, 13975934392787), (14098689438111, 14098689438114),
  (14221761988995, 14221761988998), (14345150923133, 14345150923136), (14468855128978, 14468855128981), (14592873505568, 14592873505571),
  (14717204962364, 14717204962367), (14841848419090, 14841848419093), (14966802805575, 14966802805578), (15092067061600, 15092067061603),
  (15217640136749, 15217640136752), (15343520990260, 15343520990263), (15469708590881, 15469708590884), (15596201916730, 15596201916733),
  (15722999955157, 15722999955160), (15850101702607, 15850101702610), (15977506164489, 15977506164492), (16105212355044, 16105212355047),
  (16233219297218, 16233219297221), (16361526022541, 16361526022544), (16490131570998, 16490131571001), (16619034990914, 16619034990917),
  (16748235338835, 16748235338838), (16877731679411, 16877731679414), (17007523085287, 17007523085290), (17137608636986, 17137608636989),
  (17267987422805, 17267987422808), (17398658538707, 17398658538710), (17529621088217, 17529621088220), (17660874182317, 17660874182320),
  (17792416939346, 17792416939349), (17924248484902, 17924248484905), (18056367951745, 18056367951748), (18188774479702, 18188774479705),
  (18321467215570, 18321467215573), (18454445313029, 18454445313032), (18587707932549, 18587707932552), (18721254241302, 18721254241305),
  (18855083413074, 18855083413077), (18989194628182, 18989194628185), (19123587073388, 19123587073391), (19258259941819, 19258259941822),
  (19393212432883, 19393212432886), (19528443752191, 19528443752194), (19663953111480, 19663953111483), (19799739728534, 19799739728537),
  (19935802827110, 19935802827113), (20072141636864, 20072141636867), (20208755393277, 20208755393280), (20345643337586, 20345643337589),
  (20482804716708, 20482804716711), (20620238783178, 20620238783181), (20757944795076, 20757944795079), (20895922015962, 20895922015965),
  (21034169714808, 21034169714811), (21172687165938, 21172687165941), (21311473648960, 21311473648963), (21450528448704, 21450528448707),
  (21589850855161, 21589850855164), (21729440163425, 21729440163428), (21869295673630, 21869295673633), (22009416690890, 22009416690893),
  (22149802525249, 22149802525252), (22290452491613, 22290452491616), (22431365909706, 22431365909709), (22572542104005, 22572542104008),
  (22713980403692, 22713980403695), (22855680142598, 22855680142601), (22997640659153, 22997640659156), (23139861296332, 23139861296335),
  (23282341401604, 23282341401607), (23425080326885, 23425080326888), (23568077428485, 23568077428488), (23711332067064, 23711332067067),
  (23854843607577, 23854843607580), (23998611419237, 23998611419240), (24142634875459, 24142634875462), (24286913353822, 24286913353825),
  (24431446236017, 24431446236020), (24576232907809, 24576232907812), (24721272758990, 24721272758993), (24866565183338, 24866565183341),
  (25012109578571, 25012109578574), (25157905346310, 25157905346313), (25303951892036, 25303951892039), (25450248625047, 25450248625050),
  (25596794958422, 25596794958425), (25743590308980, 25743590308983), (25890634097239, 25890634097242), (26037925747384, 26037925747387),
  (26185464687222, 26185464687225), (26333250348149, 26333250348152), (26481282165114, 26481282165117), (26629559576579, 26629559576582),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative27d8n128[i.val]!⟩

theorem supportGridValidRelative27d8n128 : supportGridRelative27d8n128.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (269/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2289257643269/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (314988357791/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12289257643269/10000000000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12289257643269/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(269/80:ℚ)) ⟨12289257643269, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (433256232257/312500000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(433256232257/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(269/80:ℚ)) ⟨433256232257, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (269/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(137637007/112643750:ℚ),(4906074279/2252875000:ℚ),(720403/1000000:ℚ),(2289257643269/10000000000000:ℚ),(314988357791/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0300_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0300_0_valid : cap_relativeHlawka330Band1Box0300_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0300_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0300_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0300_1_valid : cap_relativeHlawka330Band1Box0300_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0300_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0300_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0300_2_valid : cap_relativeHlawka330Band1Box0300_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0300_2) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0300_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0300_3_valid : cap_relativeHlawka330Band1Box0300_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0300_3) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0300_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0300_4_valid : cap_relativeHlawka330Band1Box0300_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0300_4) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0300 : ChartReplay 128 83 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 1539648709829335152173373808792182177866464294723709288880801829602131509610065217357391295212772050961929334865461505203681172580846927864217447097026327606606544620873369872778470672567661382909966206607762639189192589261731014500700749055485916664071409536641766270301471806207243634100261470835602414179286946408882217688026393696412667653127476346348515855187026491975229813005971329639826740464169247242108333428705398648036475428270298998671085444533608792489455217804625350997964996883847988076085464637024758676229395681005109208174518003187571063706480261415844090474638974667809704472146059133530842166521615948375340526680630624181995452395007657135631392985801035039879196477128539232317589930947727151918200708547952369230900375270044652779818422932725542225375325017986683801483781991011990978454537130003078826595330953454007694645926620081212583912594422504099256217018919341965985445185180154563089813872275610631865383372666189719116305661091125808179793518742445237769481240130014891877270271462438086331467373894844920085740400683636820686106423865546511771011085900623239099906376900169883401352414283499720182057921755846718234871769943731751481205583511948063185560592363825269067784685640140750457406383958342814686793098617684014237383351721224718634438261555008468795272145048452625203688920863793662344166490812926158986152827304185626844466089477634550574963004081387915090508849997110445207901534377029588909502273250974171407757778928743497795739717290477753813075550642059795008809928199054275489091601659172856002932420567080238311779940021116674417121928705424680505671761213905753613827243433869821824505557712656075861263602959884243513154053958077685253197617240622446397925111104578728044675115978981615398659813754969711147633061448527435091306766726521162633211469748661949226675630134727115654302164983178901197302366887617101887084997952093143298990155360665056319774023516780251092656800793926751019396356142622531450201912531967115780499917540113744842895589048079487111416488224471803191443282597165751348344653975312537658766936471476076006040234178658039668859671106691730433544765148062736390006196441 j.val
  caps := ![cap_relativeHlawka330Band1Box0300_0,cap_relativeHlawka330Band1Box0300_1,cap_relativeHlawka330Band1Box0300_2,cap_relativeHlawka330Band1Box0300_3,cap_relativeHlawka330Band1Box0300_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0300_0 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3751264784122671419701348128178166245964715262053240232924191570361787778660072286069882089502800920790143582057544669028648383938539448150155748035374213018174039606229279695174623322404364860479371429271217927207035010035413761540035877487923456 (-304179222202657055677053/70402343750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_1 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3758854833879416536922638036448826219429856369151449453132238795332839332128999918611827573981576673690489743560836411264814610094411040711434748421028994964653750997595139509714209349801436764594419343454658138822699101975975833365314789179805953 (-609589351722004683788481/140804687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_2 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759789345683412018330709508975160246127928820183987350349489179123367204932281457974316400037182294914978875933827094240032798929506949333992008835109824344982044479237148185871639139684120712657408205925701194307791718942296107740370385018179842 (-19511708780133702357416073/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_3 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3760164760105369532912637801559574823218240161958122736955528177450107228491040631460969545746732454569006156194137071686930081215244297057103319234279828082653737691750811320251976206101474921482750141468526063982972755971281730753907974463705344 (-39027314962906682665185249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_4 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3760101830719159391361268636379936462223058445809242433687932899602217117301037248075201676402287001567434636647184655286631852292032858843576225253186613572365745889594641221875736541688627538654343392193970172187077781160206039247825051122983041 (-39026661940919480057492649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_5 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759112776640857714364376634741851027404444682879192444827068617969781960678468623743432342523275836703887938919445749356894475610564693820181737378210356028335346737060392304540741877560654501679238570688332607716843264563435457370207079488721025 (-780327928820911036863/180230000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_6 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759035339113869602507999021391088280406857179090640335817813883509179089736012415748191201726160152153050698848725873533674954822849125244210461936527112525076129453152618893332648184982540291762365450635592699497159455803832526034751796713828481 (-390155913732813066036051/90115000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_7 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3758797400395727493362695986369526015561741798068257683499855503871560852186772094186678911917477964592765700195684715672789301422760256553352337853726932453497791471703180557283928292366387556606191879287708097814291609382536707297050602194079873 (-7802624487293054341566993/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_8 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3760450442848728156669153238393353836838496644721570012710811823409542183519477944213737038927430338678085277764235904175294259147679627728871833365426968416704452096915896727649281685275614921704627749113627657437816042892101044089045297270247682 (-39030279330166609163240319/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_9 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759586075430934780395263329280053151979088056684794377401252331099393123744739225651191377274714156440494625711367957986371867689360636369961207424702266083435702010249999844956991475864269877884226011818030672799028025702768921009757187689828610 (-39021307900527731742461727/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_10 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759360847615305751367001070691574852240587980117745742483487334186740833023346675657494635997929692949758638844914891064904414110215794307980967175905657564142960143647159692721329057860701499800295126322175395974544383003072780992246021785800962 (-39018970656501891363311727/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0300_11 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3759087511117420678245294777660206796498898845876877763336454478242679475557406747971181741430441968426858900267782619467282411006786489564166970260305339748827056053840406010796209325995659516700485562658251286265144605663905948402921337700897026 (-39016133195021004148604043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0300 : ChartTree 83 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0300_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0300_1)
        (.leaf leaf_relativeHlawka330Band1Box0300_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0300_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0300_4)
            (.leaf leaf_relativeHlawka330Band1Box0300_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0300_6)
            (.leaf leaf_relativeHlawka330Band1Box0300_7)))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0300_8)
            (.leaf leaf_relativeHlawka330Band1Box0300_9))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0300_10)
            (.leaf leaf_relativeHlawka330Band1Box0300_11)))))

private def supportIndex_relativeHlawka330Band1Box0300 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0300_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0300.support (supportIndex_relativeHlawka330Band1Box0300 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0300_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band1Box0300.support (supportIndex_relativeHlawka330Band1Box0300 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0300 : ∀ j, ((model_relativeHlawka330Band1Box0300.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0300 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0300_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0300 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0300_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0300_0_valid : leaf_relativeHlawka330Band1Box0300_0.Valid model_relativeHlawka330Band1Box0300 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0300_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_1_valid : leaf_relativeHlawka330Band1Box0300_1.Valid model_relativeHlawka330Band1Box0300 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0300_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_2_valid : leaf_relativeHlawka330Band1Box0300_2.Valid model_relativeHlawka330Band1Box0300 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0300_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_3_valid : leaf_relativeHlawka330Band1Box0300_3.Valid model_relativeHlawka330Band1Box0300 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0300_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_4_valid : leaf_relativeHlawka330Band1Box0300_4.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0300_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_5_valid : leaf_relativeHlawka330Band1Box0300_5.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0300_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_6_valid : leaf_relativeHlawka330Band1Box0300_6.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band1Box0300_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_7_valid : leaf_relativeHlawka330Band1Box0300_7.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0300_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_8_valid : leaf_relativeHlawka330Band1Box0300_8.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0300_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_9_valid : leaf_relativeHlawka330Band1Box0300_9.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0300_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_10_valid : leaf_relativeHlawka330Band1Box0300_10.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0300_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0300_11_valid : leaf_relativeHlawka330Band1Box0300_11.Valid model_relativeHlawka330Band1Box0300 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0300) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0300_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0300 : tree_relativeHlawka330Band1Box0300.Valid model_relativeHlawka330Band1Box0300 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0300_0_valid,⟨leaf_relativeHlawka330Band1Box0300_1_valid,leaf_relativeHlawka330Band1Box0300_2_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0300_3_valid,⟨⟨⟨leaf_relativeHlawka330Band1Box0300_4_valid,leaf_relativeHlawka330Band1Box0300_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0300_6_valid,leaf_relativeHlawka330Band1Box0300_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0300_8_valid,leaf_relativeHlawka330Band1Box0300_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0300_10_valid,leaf_relativeHlawka330Band1Box0300_11_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0300 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0300.orders model_relativeHlawka330Band1Box0300.signs := by
    simpa only [model_relativeHlawka330Band1Box0300,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0300.orders model_relativeHlawka330Band1Box0300.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0300.orders model_relativeHlawka330Band1Box0300.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0300.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0300_0_valid
    · exact cap_relativeHlawka330Band1Box0300_1_valid
    · exact cap_relativeHlawka330Band1Box0300_2_valid
    · exact cap_relativeHlawka330Band1Box0300_3_valid
    · exact cap_relativeHlawka330Band1Box0300_4_valid
  have hExtra : model_relativeHlawka330Band1Box0300.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0300.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0300,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0300.signs i (model_relativeHlawka330Band1Box0300.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0300 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0300,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0300 valid_relativeHlawka330Band1Box0300
private def cap_relativeHlawka330Band1Box0301_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0301_3_valid : cap_relativeHlawka330Band1Box0301_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0301_3) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0301_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0301_6_valid : cap_relativeHlawka330Band1Box0301_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0301_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0301 : ChartReplay 128 37 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 4279258510738582710499063946375165950946913896588948421228277412108452927793743220395239957064504798236089712218315766633507907431762250743262044486407447444008202411275984529673501101242867968074810716774247214616728278822959580967162246732671619249466985726363561037331821106455833210465512909786587477657778363894705195080015541540067668104571164992404744821657885507715663129947135540447810633086883158363387421998211468854473963195354474894250029592164981683572327377418859137528174860337652250786866067232768982229821757472730921503659890667525310311469436761849442295431457023907660279173398343885532295894720883000883637234606024222929169452047352244833976786950827824352211487644475190298459522338852703820728614054540214695732073833849163978635600523583740558933578823650927313928122205140501986353134666465497119099016214591503504752830649588464990933411357293527488572607759364567906905865281254583955210599191392529428813512814617597707022143172 j.val
  caps := ![cap_relativeHlawka330Band1Box0300_0,cap_relativeHlawka330Band1Box0300_1,cap_relativeHlawka330Band1Box0300_2,cap_relativeHlawka330Band1Box0301_3,cap_relativeHlawka330Band1Box0300_3,cap_relativeHlawka330Band1Box0300_4,cap_relativeHlawka330Band1Box0301_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0301_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3760404756531090889441031287391862034033352166434173639822542630283399495242960104130715197688971351390120885238165217993843110431220683648605316727993170052183609193642861987730357651215337317210172846124847549315830196471922653051232983020097792 (-2439362844777418627432049/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3758629788392307088615843711478933959335011281960418428783383834323429181456351977470408533927388122316364174115818336974282831536422183292014717816649096694306946011480123753241996321079734705330384280592096875657794186357916780730903152078246144 (-609552846271301568094731/140804687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3757825146588164364938218141936480836449560259815769317117684653328944270709379060693389385669809767077911604976753001619512654628357828113827330030105501715482903117473238797049523365127237057885273776338962942591055421546453302393034851498742017 (-39003031108912822358992649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3759482460737912072574555697905073168989121401138831232383272412343423126994739819629572577529225372319326999836607129125839179774551064126610553460457741322033721435982435252589581160368877431139385869730154292885684999006224320427051194012553473 (-39020232464740350338640603/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3756676060163473613766015785231830588078326711940218281700929812093322619599926756176464455893769464291698243067174828822843269009617304083964001898035657098090051667554877615534665495356831287611499390119293840615025789317518002530118953485586560 (-2436944078480887727032049/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3760092349636137597035156123585192440895334439972619420802884114577059785412631689812584578680410913828768844268241984183406268815678977699922372664602546075386354511789167942844140168754028004668469669141422480100153120501363158148164137320337665 (-1219580074556259020355087/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0301_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3756475394604134190654347625699136546088514962734901088710718019114943827152158898772257877722471412665659934126043825475940414256056941003094695903312590814737785263357529288145861413912560787111595761185678799862254904266374410082814343060922496 (-38989021545062600821079043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0301 : ChartTree 37 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0301_0)
      (.leaf leaf_relativeHlawka330Band1Box0301_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0301_2)
          (.leaf leaf_relativeHlawka330Band1Box0301_3))
        (.leaf leaf_relativeHlawka330Band1Box0301_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0301_5)
        (.leaf leaf_relativeHlawka330Band1Box0301_6)))

private theorem support_relativeHlawka330Band1Box0301 : ∀ j, ((model_relativeHlawka330Band1Box0301.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0301_0_valid : leaf_relativeHlawka330Band1Box0301_0.Valid model_relativeHlawka330Band1Box0301 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0301_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_1_valid : leaf_relativeHlawka330Band1Box0301_1.Valid model_relativeHlawka330Band1Box0301 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0301_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_2_valid : leaf_relativeHlawka330Band1Box0301_2.Valid model_relativeHlawka330Band1Box0301 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0301_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_3_valid : leaf_relativeHlawka330Band1Box0301_3.Valid model_relativeHlawka330Band1Box0301 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0301_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_4_valid : leaf_relativeHlawka330Band1Box0301_4.Valid model_relativeHlawka330Band1Box0301 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0301_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_5_valid : leaf_relativeHlawka330Band1Box0301_5.Valid model_relativeHlawka330Band1Box0301 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0301_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0301_6_valid : leaf_relativeHlawka330Band1Box0301_6.Valid model_relativeHlawka330Band1Box0301 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0301) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0301_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0301 : tree_relativeHlawka330Band1Box0301.Valid model_relativeHlawka330Band1Box0301 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0301_0_valid,leaf_relativeHlawka330Band1Box0301_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0301_2_valid,leaf_relativeHlawka330Band1Box0301_3_valid⟩,leaf_relativeHlawka330Band1Box0301_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0301_5_valid,leaf_relativeHlawka330Band1Box0301_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0301 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0301.orders model_relativeHlawka330Band1Box0301.signs := by
    simpa only [model_relativeHlawka330Band1Box0301,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0301.orders model_relativeHlawka330Band1Box0301.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0301.orders model_relativeHlawka330Band1Box0301.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0301.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0300_0_valid
    · exact cap_relativeHlawka330Band1Box0300_1_valid
    · exact cap_relativeHlawka330Band1Box0300_2_valid
    · exact cap_relativeHlawka330Band1Box0301_3_valid
    · exact cap_relativeHlawka330Band1Box0300_3_valid
    · exact cap_relativeHlawka330Band1Box0300_4_valid
    · exact cap_relativeHlawka330Band1Box0301_6_valid
  have hExtra : model_relativeHlawka330Band1Box0301.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0301.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0301,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0301.signs i (model_relativeHlawka330Band1Box0301.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0301 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0301,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0301 valid_relativeHlawka330Band1Box0301
private def cap_relativeHlawka330Band1Box0302_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_5_valid : cap_relativeHlawka330Band1Box0302_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_5) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0302_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_6_valid : cap_relativeHlawka330Band1Box0302_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0302_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9977444584811/10000000000000:ℚ),(252879/12500000:ℚ),(10623/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_7_valid : cap_relativeHlawka330Band1Box0302_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_7) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0302_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9975246591061/10000000000000:ℚ),(1011453/50000000:ℚ),(394423/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_8_valid : cap_relativeHlawka330Band1Box0302_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_8) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(893606993/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0302_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1997370579079/2000000000000:ℚ),(1270367/100000000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_9_valid : cap_relativeHlawka330Band1Box0302_9.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_9) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0302_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(995862795767/1000000000000:ℚ),(2775697/100000000:ℚ),(218049/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0302_10_valid : cap_relativeHlawka330Band1Box0302_10.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0302_10) (p:=(269/80:ℚ)) (caps:=![⟨(7186158187/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7186158187/2000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0302 : ChartReplay 128 98 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 33688991220211651216134494778015723813141333697908650614205813169467016487813019985257118629912967904220751648463597862092618414957320975819304698140286058511245431669022622029087107268966605323744138618242046642756125862119530983872051264649645979573667767809969253601758292997121464124143796875501224216337389046962292733488663877802714038691716133842656682093623887678240280152142406424469677264378788267865183790324107309844984524674696864795320727750339191280298416534826461868728527110692412506235790621445770510693176663267232836237029400232645324048156704344618990457083465808857415999646962372133469656448774747604534009697948340301378985894429099029418850688662310889087759834731214599043010012823144525562437338345991926896326980575231289568088394470952806153870817163040201214638495517063462332538973632248437797372501685576068780020236299993355779859668136636837568719386742774345656492865223303537190520125101550542137644936280757686335842352659222049279662929581730659374300635147362242820086117111007031495311776577743451735930200913122316266107032173175761371648587249382920772623070700530894863099107819895182936385312462058788702016153944169152804958891998274766872179816100942269081895350457254020993218609559238979189115837587207020734095759482890334133366273513562048116257530267023075455876709920198636086517519060928605694500887617563199009708400738615150238254751555505684680514587954505081202670585332495846382901711477524666237063450426504956453943994884780425425990264059123912437787447476292313473814806036352299599011599892590326383628511929345492821613888047351015985758960479757449993128462581221392776042889306184561720245353795591713943434265346604770691524469974885682833895072939494678318977501402789146622969439133506354899591916299654742109980884695262141154899403173959620225160171444448047523785275353471715045180720660845118669708998917644809801426220251786103941843215485585442193479523269247389791635043655546835087239681760183862580678984043839529283291451059864034834912452726809944942402799649099083061115084569424603348948381249476908969887106514686311880102565099371152710289917532012915654040931856097188441379089888195116671628474635782640788958900078341964411563838468440034972992000311005816644712450837381294248846676477183405626969547087452041605492210838050646622033886214835812471328620934447924946934311326007186322392476247453720189352050377702307863753113157923557724466772428589954294608178952189388807459042065518058183446038557285604658217002223945327596354942793445415399484 j.val
  caps := ![cap_relativeHlawka330Band1Box0300_1,cap_relativeHlawka330Band1Box0301_3,cap_relativeHlawka330Band1Box0300_0,cap_relativeHlawka330Band1Box0301_6,cap_relativeHlawka330Band1Box0300_3,cap_relativeHlawka330Band1Box0302_5,cap_relativeHlawka330Band1Box0302_6,cap_relativeHlawka330Band1Box0302_7,cap_relativeHlawka330Band1Box0302_8,cap_relativeHlawka330Band1Box0302_9,cap_relativeHlawka330Band1Box0302_10,cap_relativeHlawka330Band1Box0300_4,cap_relativeHlawka330Band1Box0300_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0302_0 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760008244094716461306228164729948652998580189785387017906033117630749908286980980402633067226842971662237530955624168202203331270873343156480581873276243942488418502409898332007390433663750942759128011052701701992766901380244348520789361795899521 (-1219552793659288187396511/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_1 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3758301466822281704643029453875726648265964724207828137722609084552941499275249903052761172335594580044379775929037735962356597317926999112799205104149260812626513379978836465848931171190442958045688238940205705599205083076151417239450386325028993 (-39007974567346188735609681/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_2 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760066380845553259360389359591062881506213094833943209945080302212476390825822118238957922091744283394103084323849956141728927615648359141144558183852871088756181817273313473531138911380752774045015841351747309195848955146566467184698311169167620 (-39026292395816551359171513/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_3 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3753172799986936589271055229198987734054388963067051802096758898162210630132624131254535401078148014358743433970042327767183042664191140842562402858444766251036171119691550962442287019135310392374256687843417712742513882582884268618363342092288131 (-3895474365322114885895973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_4 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760480344725951029275509532278332661584948915404010571980282666921548514857822010122329388251206460436052375467543535849434948632830263797033932063709528950526018937422963630432956015764660367737840703292070365190175788865017014986068719558779011 (-7806117868334879684825973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_5 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760520717469587524651393213803547315852283235807003563761225580298531939252674848556725490597098782602182396772470106586129971618387379285772695710347462396756815019465870167255854905216939487392616883567619146056993435558119343377557859164639496 (-39031009113892104967400559/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_6 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3759788303806157615417108220817203887180881818520307393578931290318374684880935551238421192540945744443984059681182495415648546067556435715725361869425214016637861042255084414015165301399467499286044147055733015675356614154478053079407565464584322 (-1951170349935240913898811/450575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_7 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3756900037726396769317539232012550707322015135588174192254036668893946809737223906233878204253076953397077370068930225522991158559673656466235763801945566462094345089102785301165370067784160486738438689857719041171590864082955634653132001963823364 (-3899342874623468440130973/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_8 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3759417161080946028575771868686967600633573625801591701442706734635658540930806754181634176087244498249353031212732750339794000040579167104304757994717688493670924022871911257441357397064949505845285564729823286027216791106243347671436584971419778 (-9754888653048410720853363/2252875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_9 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3759976544979229409846874946998802544147587521892098779409664931336681731722473614135438152626639017677072409594646869326009551303548057528762043693526054463806659034647288087985528351552177885235719599838979102330142005361134874390570841285296258 (-3902536222014298183101483/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_10 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760350500773029281704773666874989642682061365047815929694138147612297448149764278033916885359281199287176763188854471722070329660514558751803498009680355922966022550185059636532084173159234931086423328525845303069216205154853193591558369391825164 (-19514621245805598173216073/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_11 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3758800812543738249414422965777875671616226049279709447985732243487321901916641489056174835199878455330177937549524494492309751770493552042246644579775088215856205244627087096811972312032276682839219147559945926697735593421198604446174690958266628 (-39013157335276232331242649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_12 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3759573572903873795031015713404603177675445405238615213142279649868321699725412958001066923309040969017011416511627941962716343915780955484444591285455250883104891950860244570852863742985360205015714579608483286488047456536599748853593841053618436 (-7804235543517835396776993/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_13 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3760025278787838279747816968001216934257975200806987753028134656781014306268462033515696262385605562727206403140953713689545603487990000927575544621121062567118863839875639272970897256408657220994283937442512673267483729351769027902495602746843266 (-39025866906047866550946897/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0302_14 : ReplayLeaf 98 13 := (decodeReplayLeaf 16 3758567822742558259547893831020433291002304952387857772087632737330863379013105848293656973903120140674286697870155445948654441568048114147679116665470506780174377444094048751434905276698170438246033979094565232648006490646646547920384966865080588 (-39010739408163303309779043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0302 : ChartTree 98 13 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0302_0)
      (.leaf leaf_relativeHlawka330Band1Box0302_1))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0302_2)
              (.leaf leaf_relativeHlawka330Band1Box0302_3))
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band1Box0302_4)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0302_5)
                  (.leaf leaf_relativeHlawka330Band1Box0302_6)))
              (.leaf leaf_relativeHlawka330Band1Box0302_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0302_8)
            (.leaf leaf_relativeHlawka330Band1Box0302_9)))
        (.leaf leaf_relativeHlawka330Band1Box0302_10))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0302_11)
            (.leaf leaf_relativeHlawka330Band1Box0302_12))
          (.leaf leaf_relativeHlawka330Band1Box0302_13))
        (.leaf leaf_relativeHlawka330Band1Box0302_14)))

private def supportIndex_relativeHlawka330Band1Box0302 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0302_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0302.support (supportIndex_relativeHlawka330Band1Box0302 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0302_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band1Box0302.support (supportIndex_relativeHlawka330Band1Box0302 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0302 : ∀ j, ((model_relativeHlawka330Band1Box0302.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0302 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0302_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0302 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0302_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0302_0_valid : leaf_relativeHlawka330Band1Box0302_0.Valid model_relativeHlawka330Band1Box0302 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0302_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_1_valid : leaf_relativeHlawka330Band1Box0302_1.Valid model_relativeHlawka330Band1Box0302 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0302_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_2_valid : leaf_relativeHlawka330Band1Box0302_2.Valid model_relativeHlawka330Band1Box0302 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0302_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_3_valid : leaf_relativeHlawka330Band1Box0302_3.Valid model_relativeHlawka330Band1Box0302 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0302_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_4_valid : leaf_relativeHlawka330Band1Box0302_4.Valid model_relativeHlawka330Band1Box0302 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0302_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_5_valid : leaf_relativeHlawka330Band1Box0302_5.Valid model_relativeHlawka330Band1Box0302 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0302_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_6_valid : leaf_relativeHlawka330Band1Box0302_6.Valid model_relativeHlawka330Band1Box0302 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0302_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_7_valid : leaf_relativeHlawka330Band1Box0302_7.Valid model_relativeHlawka330Band1Box0302 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0302_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_8_valid : leaf_relativeHlawka330Band1Box0302_8.Valid model_relativeHlawka330Band1Box0302 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0302_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_9_valid : leaf_relativeHlawka330Band1Box0302_9.Valid model_relativeHlawka330Band1Box0302 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0302_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_10_valid : leaf_relativeHlawka330Band1Box0302_10.Valid model_relativeHlawka330Band1Box0302 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0302_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_11_valid : leaf_relativeHlawka330Band1Box0302_11.Valid model_relativeHlawka330Band1Box0302 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0302_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_12_valid : leaf_relativeHlawka330Band1Box0302_12.Valid model_relativeHlawka330Band1Box0302 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0302_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_13_valid : leaf_relativeHlawka330Band1Box0302_13.Valid model_relativeHlawka330Band1Box0302 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0302_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0302_14_valid : leaf_relativeHlawka330Band1Box0302_14.Valid model_relativeHlawka330Band1Box0302 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0302) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0302_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0302 : tree_relativeHlawka330Band1Box0302.Valid model_relativeHlawka330Band1Box0302 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0302_0_valid,leaf_relativeHlawka330Band1Box0302_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0302_2_valid,leaf_relativeHlawka330Band1Box0302_3_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0302_4_valid,⟨leaf_relativeHlawka330Band1Box0302_5_valid,leaf_relativeHlawka330Band1Box0302_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0302_7_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0302_8_valid,leaf_relativeHlawka330Band1Box0302_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0302_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0302_11_valid,leaf_relativeHlawka330Band1Box0302_12_valid⟩,leaf_relativeHlawka330Band1Box0302_13_valid⟩,leaf_relativeHlawka330Band1Box0302_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0302 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0302.orders model_relativeHlawka330Band1Box0302.signs := by
    simpa only [model_relativeHlawka330Band1Box0302,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0302.orders model_relativeHlawka330Band1Box0302.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0302.orders model_relativeHlawka330Band1Box0302.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0302.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0300_1_valid
    · exact cap_relativeHlawka330Band1Box0301_3_valid
    · exact cap_relativeHlawka330Band1Box0300_0_valid
    · exact cap_relativeHlawka330Band1Box0301_6_valid
    · exact cap_relativeHlawka330Band1Box0300_3_valid
    · exact cap_relativeHlawka330Band1Box0302_5_valid
    · exact cap_relativeHlawka330Band1Box0302_6_valid
    · exact cap_relativeHlawka330Band1Box0302_7_valid
    · exact cap_relativeHlawka330Band1Box0302_8_valid
    · exact cap_relativeHlawka330Band1Box0302_9_valid
    · exact cap_relativeHlawka330Band1Box0302_10_valid
    · exact cap_relativeHlawka330Band1Box0300_4_valid
    · exact cap_relativeHlawka330Band1Box0300_2_valid
  have hExtra : model_relativeHlawka330Band1Box0302.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0302.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0302,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0302.signs i (model_relativeHlawka330Band1Box0302.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0302 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0302,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0302 valid_relativeHlawka330Band1Box0302
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0300 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0301 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0302 p ha hb X h he ht

#print axioms solution
