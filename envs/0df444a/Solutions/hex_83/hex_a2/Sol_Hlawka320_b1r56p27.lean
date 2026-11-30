-- Prove2me | solution 1 for Hlawka320.b1r56p27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:56:58.696125+00:00
-- url     : https://prove2.me/submissions/4b5833b5-aa7f-497b-b908-72e3631a09d8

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

def gridExponentsRelative523d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225893487562, 10225893487565), (10453324033787, 10453324033790), (10682278570331, 10682278570334),
  (10912744334020, 10912744334023), (11144708855320, 11144708855323), (11378159947415, 11378159947418), (11613085695829, 11613085695832),
  (11849474448587, 11849474448590), (12087314806845, 12087314806848), (12326595615995, 12326595615998), (12567305957185, 12567305957188),
  (12809435139257, 12809435139260), (13052972691051, 13052972691054), (13297908354072, 13297908354075), (13544232075494, 13544232075497),
  (13791934001475, 13791934001478), (14041004470774, 14041004470777), (14291434008651, 14291434008654), (14543213321026, 14543213321029),
  (14796333288894, 14796333288897), (15050784962979, 15050784962982), (15306559558608, 15306559558611), (15563648450797, 15563648450800),
  (15822043169548, 15822043169551), (16081735395323, 16081735395326), (16342716954710, 16342716954713), (16604979816255, 16604979816258),
  (16868516086462, 16868516086465), (17133318005945, 17133318005948), (17399377945727, 17399377945730), (17666688403683, 17666688403686),
  (17935242001112, 17935242001115), (18205031479442, 18205031479445), (18476049697051, 18476049697054), (18748289626203, 18748289626206),
  (19021744350106, 19021744350109), (19296407060054, 19296407060057), (19572271052694, 19572271052697), (19849329727369, 19849329727372),
  (20127576583561, 20127576583564), (20407005218427, 20407005218430), (20687609324407, 20687609324410), (20969382686922, 20969382686925),
  (21252319182144, 21252319182147), (21536412774840, 21536412774843), (21821657516292, 21821657516295), (22108047542274, 22108047542277),
  (22395577071105, 22395577071108), (22684240401754, 22684240401757), (22974031912016, 22974031912019), (23264946056732, 23264946056735),
  (23556977366078, 23556977366081), (23850120443892, 23850120443895), (24144369966069, 24144369966072), (24439720678984, 24439720678987),
  (24736167397985, 24736167397988), (25033705005909, 25033705005912), (25332328451659, 25332328451662), (25632032748812, 25632032748815),
  (25932812974272, 25932812974275), (26234664266961, 26234664266964), (26537581826546, 26537581826549), (26841560912203, 26841560912206),
  (27146596841416, 27146596841419)
]

def supportGridRelative523d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative523d160n64[i.val]!⟩

theorem supportGridValidRelative523d160n64 : supportGridRelative523d160n64.Valid (523/363:ℚ) (523/363:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (261/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94686116337/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (163658786211/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494686116337/400000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494686116337/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(261/80:ℚ)) ⟨494686116337, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2800748154107/2000000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2800748154107/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(261/80:ℚ)) ⟨2800748154107, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (261/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(402229907/339300000:ℚ),(127573073/56550000:ℚ),(71317/100000:ℚ),(94686116337/400000000000:ℚ),(163658786211/1000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560270_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_0_valid : cap_relativeHlawka320Band1BoxCap560270_0.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_0) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(277139/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_1_valid : cap_relativeHlawka320Band1BoxCap560270_1.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_1) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_2_valid : cap_relativeHlawka320Band1BoxCap560270_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_2) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(1187679/50000000:ℚ),(277139/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_3_valid : cap_relativeHlawka320Band1BoxCap560270_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_3) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1326357/100000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_4_valid : cap_relativeHlawka320Band1BoxCap560270_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_4) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9947593516541/10000000000000:ℚ),(2373507/100000000:ℚ),(2373507/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_5_valid : cap_relativeHlawka320Band1BoxCap560270_5.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_5) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001107/10000000000000:ℚ),(1326357/100000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_6_valid : cap_relativeHlawka320Band1BoxCap560270_6.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_6) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1325323/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_7_valid : cap_relativeHlawka320Band1BoxCap560270_7.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_7) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560270_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1187679/50000000:ℚ),(1325323/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560270_8_valid : cap_relativeHlawka320Band1BoxCap560270_8.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560270_8) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560270 : ChartReplay 64 122 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative523d160n64 (by decide) (523/363:ℚ) 149264943996233183661171319925844605142146068295762048342012652648701107074717346687860538174530965577523249364065528984058705090351865741979383413129578221404337077405242318208763921130445238981350541951131769973609465677279478569642204787041791920737287775253683469656557258914614228498955280285230094034574426308399990448355936513824290800651954390271791918927612913241635263780449078589211387119829385889756450154025628078513397849061426876610816576098687725534736922485823019088724360332586671561348643944084887818558727151469649738606188926469701511182512375605120721067584830949846613544815101137113402570729322769431004953940890458803478852820286616559579279766146507962898003356925598246808737031304769379021683284081988122927603951305197167055484263103270363412012516350115019664232009250813265011885638797155093833249209114465634776795373204675597547426380336634797508037536604372408108613401049107061889028578676469694883368113649009417585610664645002231117253209151327174125077184046549569580920748352814569609088336283974655584179383060069316998322445021573829797520503124031943892704851044145296584122474451639348649455629765320140575983229189913883065267463640093426710211724770578075715005323286762933653927583077937767787468842251351382339469742108563004823097401155109161358604640752888048756481481756489763114574607605408414000605602028242216595202302613607762216515269983180714499662369341284314887771560802862491408031107000729472671460745909967584231870398322452948651047933263686956277323917386935863539531557773499466933427732112858068595378780617187545267172322829109362540284177197578483440488917650102002304100547950795494670749618337925706458857519354451993560935001073851777840732901984249968213893554471147665273287989948084805260456331045339161273088940113962360186688632961070708652368639675650720551491948945036067275257222317420477986742000466416015695225350900816174259986916047957724340558766208241836589721412602843875500822192167156408842921401217989608581540315599530463391822108393088057582867965902008620535798335850115578218299617983579178947139161176258709785839311785802613221295210010334741397800971564791427573727714207636545909910015136447530302833374500558484140344645443446549669187223275041820423482190030928793917214826413539933737178234360101951905944072878928974259114521283961918808247700172639039200521484928469500508475717967146445504071552489986959611156688330466917537023207795645934374305552955492525117999793238582778126109763017193007393133512646070430202050307322773118815869238865320038223201130025158632593013274454386762883764550496321653624258649678501530897354800513413168152178686893581651374271810853198619018190530070936872171898389323927315079107005769122768010768953684288980946709742519259546241817990539032588300360425941654100195256794233130611965760263136714788412299594457493408939100923043475500528535334667720923639045896085091529674528143484575090701238757504344686921665244415671557402749207898280853225354182501878694720950811731993713293913770211132445617433886028671800398037027616883952791513038276537111778158839864199700399598833402593139937587155954451488160592340912595 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560270_0,cap_relativeHlawka320Band1BoxCap560270_1,cap_relativeHlawka320Band1BoxCap560270_2,cap_relativeHlawka320Band1BoxCap560270_3,cap_relativeHlawka320Band1BoxCap560270_4,cap_relativeHlawka320Band1BoxCap560270_5,cap_relativeHlawka320Band1BoxCap560270_6,cap_relativeHlawka320Band1BoxCap560270_7,cap_relativeHlawka320Band1BoxCap560270_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560270_0 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3568948428390566652353127436616649031361372321119850692214470218314092225274398373182044087574978552300898677153364388798564909313643341699447769842721174973653554830926261658006145113976757608909805826591678131933370692267649145537011792562245888 (-193711914738848753512423/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_1 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3568857264130742716959595707654424689100417905485429362653248575795562494085903639158485387959793615982801503460874780312989603027459117902440764785415851230417693086697080397748843181436765841693092818224194048381722265098761898060444613888430209 (-774827865362026965075049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_2 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570837586276513810347383246714879241282289133922347652649959201199082930462665464684816444835498619981184801260775484771784329182803631592082640485909588556912740360318436719123163770829439865902775456630472655717533215785984390696299018060767361 (-155051566050159563815133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_3 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3568879664491727505507267277954939640368962006984493711678190710873073490389283965353096676185566890790457531343008619778578894982961072429390492537358316884680856486357828688546191503382248962216629687058825403851777290060821720879785209078370560 (-193708185860953605800077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_4 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3568837546603689210624485197988618529623822768595574337277118815774790320849420920063522546669579952706711043530706987668978639838299116549745552581608035967661306592683720654892065401403550743972350736052716989816117352872921477940230299314094209 (-387411789999681163450049/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_5 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570868191420882952602310922869661705529755633148810897673106946243708553977987483240851875827260209059836203690273644339325547459976400475946286000692247930759477013948970464324196608547526897838310549926583702981158557468119840667198312222548097 (-775264455381064624675357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_6 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570840008641131646618208140744160150043153808987032958965594138704003103701433577673993239479970922686861069318985849614373498484626230153155473207244385506824924824789829169899940381709026838674943776932012862569672583080611220520609279127150720 (-775258342557668816275567/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_7 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570801954074387580266529022608627619157297841710810062212072811863077468417774387026653114747261004988635419670816631865839334200109840017755511939562128325367172446498833965299670511415036512459023282312870726943837603427873787335649037433651328 (-969062588909314637/235625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_8 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3569151724689975277646666020125472564013582816226164605290054287677736351419055050318932249932171707619211113423785241054615877153741536066551371266645790321014724865144141704695203867019760897090284179014748446994494163476789074064495500754833669 (-96861474472976132531327/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_9 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3569043213173853227277628254187178811354645020979447714368469842082104819102257531713814787866808488430933509668787026324432356610675604347062279409424331653322056364456054994648912178330614195064803076792951597042120949875742009824012898691862789 (-774868258580097103125049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_10 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3569144040845218830677524789751624902771338178207203943797393996979695884273254092748442567616057308911351297981197418043717902201252362107219280756032798381853817047921664660581312416238766529237647158952455094739095795393470764066995332528099589 (-774890129647900593124741/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_11 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3569180532596080110925864458322486597458346950632327331965837852193014475875260598138504306583217907452982647451935852016954000348143088317400291268984401637689614327998316759053110765660490461773614514635127554512757366408287183338926195641307397 (-774898059948333868562647/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_12 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3560732314591209431906990332970239231357897167298465441814731643548738064072597299287090505287463572370257682107722219255448263277014538507945376868674640840913266392816267639049715884829710220824785300796032393275489595799464677031395149702385926 (-773063891372659092485677/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_13 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570599908027685676849666585105444637800934358828824063866231608886204944609007011575302026345627170719715918624333951702604920164966436266486723729016676717568231103959810833353746603911018839143486910612395863423427624585552940508855034557124866 (-193801552849560967587577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_14 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3570821984164617517974382824786095182494281275316483794289344674187626779710262698622839683201901441578532092241015715143338455832667648611408131072085775307617577027769182872848845270133214041932138439466153813973967431792925240139604099237826824 (-193813608525329716943827/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560270_15 : ReplayLeaf 122 9 := (decodeReplayLeaf 16 3560747265529820996124345067506505820676690691439003438748666180207019002157665966400741100601215765620182850980163823617807749620719118416535837792424080271847801245295637540660576420942064583794671998007198328786700776872242680517046894808158470 (-773067113200814324010061/188500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560270 : ChartTree 122 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560270_2))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560270_5)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560270_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560270_7))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560270_11)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560270_12))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560270_13)
        (.leaf leaf_relativeHlawka320Band1BoxCap560270_14))
      (.leaf leaf_relativeHlawka320Band1BoxCap560270_15))

private def supportIndex_relativeHlawka320Band1BoxCap560270 {n : ℕ} (start : ℕ) (h : start+n≤122)
    (j : Fin n) : Fin 122 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560270_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560270.support (supportIndex_relativeHlawka320Band1BoxCap560270 0 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560270_through122 : ∀ j : Fin 58, ((model_relativeHlawka320Band1BoxCap560270.support (supportIndex_relativeHlawka320Band1BoxCap560270 64 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560270 : ∀ j, ((model_relativeHlawka320Band1BoxCap560270.support j).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560270 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560270_through64 a
    rwa [hEq] at hValid
  by_cases ht122 : j.val<122
  · let a : Fin 58 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560270 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560270_through122 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560270_0_valid : leaf_relativeHlawka320Band1BoxCap560270_0.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560270_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_1_valid : leaf_relativeHlawka320Band1BoxCap560270_1.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560270_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_2_valid : leaf_relativeHlawka320Band1BoxCap560270_2.Valid model_relativeHlawka320Band1BoxCap560270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560270_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_3_valid : leaf_relativeHlawka320Band1BoxCap560270_3.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560270_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_4_valid : leaf_relativeHlawka320Band1BoxCap560270_4.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560270_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_5_valid : leaf_relativeHlawka320Band1BoxCap560270_5.Valid model_relativeHlawka320Band1BoxCap560270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560270_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_6_valid : leaf_relativeHlawka320Band1BoxCap560270_6.Valid model_relativeHlawka320Band1BoxCap560270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560270_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_7_valid : leaf_relativeHlawka320Band1BoxCap560270_7.Valid model_relativeHlawka320Band1BoxCap560270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560270_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_8_valid : leaf_relativeHlawka320Band1BoxCap560270_8.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560270_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_9_valid : leaf_relativeHlawka320Band1BoxCap560270_9.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560270_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_10_valid : leaf_relativeHlawka320Band1BoxCap560270_10.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560270_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_11_valid : leaf_relativeHlawka320Band1BoxCap560270_11.Valid model_relativeHlawka320Band1BoxCap560270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560270_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_12_valid : leaf_relativeHlawka320Band1BoxCap560270_12.Valid model_relativeHlawka320Band1BoxCap560270 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560270_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_13_valid : leaf_relativeHlawka320Band1BoxCap560270_13.Valid model_relativeHlawka320Band1BoxCap560270 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560270_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_14_valid : leaf_relativeHlawka320Band1BoxCap560270_14.Valid model_relativeHlawka320Band1BoxCap560270 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560270_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560270_15_valid : leaf_relativeHlawka320Band1BoxCap560270_15.Valid model_relativeHlawka320Band1BoxCap560270 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560270) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560270_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560270 : tree_relativeHlawka320Band1BoxCap560270.Valid model_relativeHlawka320Band1BoxCap560270 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560270_0_valid,leaf_relativeHlawka320Band1BoxCap560270_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560270_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560270_3_valid,leaf_relativeHlawka320Band1BoxCap560270_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560270_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560270_6_valid,leaf_relativeHlawka320Band1BoxCap560270_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560270_8_valid,leaf_relativeHlawka320Band1BoxCap560270_9_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560270_10_valid,leaf_relativeHlawka320Band1BoxCap560270_11_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560270_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560270_13_valid,leaf_relativeHlawka320Band1BoxCap560270_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560270_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560270 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560270.orders model_relativeHlawka320Band1BoxCap560270.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560270,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560270.orders model_relativeHlawka320Band1BoxCap560270.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560270.orders model_relativeHlawka320Band1BoxCap560270.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560270.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560270_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560270.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560270.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560270,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560270.signs i (model_relativeHlawka320Band1BoxCap560270.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560270 p (261/80 : ℝ) (523/160:ℚ) (523/363:ℚ) supportGridRelative523d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative523d160n64,support_relativeHlawka320Band1BoxCap560270,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560270 valid_relativeHlawka320Band1BoxCap560270
private def model_relativeHlawka320Band1BoxCap560271 : ChartReplay 64 83 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative523d160n64 (by decide) (523/363:ℚ) 3205051991005968898006172241927720589418123000454850864355051022233048790041048506992376010217652918121025228695561636976707527162371884880531500826375483427663907649241986089657229859721761085869208256366673592289091497559105293486946398081174923978024067361859910662276267903807369859933563263042928104768940806405259870030908395161425145860320533115796277608074068949920393321727657962326342828799108452517190404350521182604143601669801292274643999682354217592303984985066533095257932760755024352371055356653955868453548959317252832002716504025032509674476389827459678096118232011329785760304374086204440929337035301268312694047584589618653882160310122179838027884773233099584429600852097520620155087012203427825199343472317079508362418274325191966818688450264775371771309027157790281340757168953328931437869753879819836344574351345061081567534075175384578802328136839483428229223972077765458473623212467292824666505416664120580030258817075033150558152138278560771254097310336478193328219035693236289539387919202860939227305817275098681170139692942668613973670308323143210702784312693485650045301760224079344817135938040720168414201814373641665784261557323961829452169398430912086519517652135884321625754304638405714620208849391271935981798834623638285466081000134958683743531352999420995503063146498236517201381314384368298324918880728497472271728114936849330149642345114332338737561413602259196252096424316611627708649356645949012202920745345755349671003805422458333684290062281674554057530607269580806067532010135432118714556713691267105982757986536351273051034234497034488782958238312670764510150087857268639556325359744025597718112792638956571256469874773351896886227960175615683516083487300696330998939437487733497658300101936086865582293212318280768400731486183956984672305516255047271135113883611925994352886578571033348297152745834705632660834338485806601497542248310502241397060522970011002928846841850711338078538719093824651643079439141692974912526609212361937922952164940139981640326947212204262672516857913588630998903888894357251907665763679582080631868396535580993158583538833790314628449657440923845775825467821997578108116393938 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560270_0,cap_relativeHlawka320Band1BoxCap560270_2,cap_relativeHlawka320Band1BoxCap560270_3,cap_relativeHlawka320Band1BoxCap560270_4,cap_relativeHlawka320Band1BoxCap560270_1,cap_relativeHlawka320Band1BoxCap560270_7,cap_relativeHlawka320Band1BoxCap560270_6,cap_relativeHlawka320Band1BoxCap560270_8,cap_relativeHlawka320Band1BoxCap560270_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560271_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3570263720284383956103223480016534092565610168099272492429626451609402178579491080824973436127100576017802429817858985383472704319533556462031865062971400524448971936057303300616628752072030104251927945760098015445091618605655052710905160715620608 (-1937833052760454519/471250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3569152167487808951823127233095046932252638178371994180029550423467639746538210470217640956548910724218304536168709653736600341753757277637570606889003111868304824675001761330374684364144113268514938595804486010380844932985181241259211149259354240 (-774891902595253161825049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3568092734600922441351894930560436953048053666932584579818276296324096132618448309348940347564426935961887456201246136986224413586385681501253640004075354698122859629466236052078247669599694654060049986051622244777349906171735668813324501731397891 (-774661885773484054624741/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3561431336088613142525697418065608059802330379913490355386598854882472217313136586707839236974553256380163430413512056052705559850172144715787664052318582509757898294511286663528763042487011576280338357336136649121466461154403983826412074001383554 (-3092862536890105687/754000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3570874989669972586353322615031760646960192624790185478663718813227825691601902661303578726064357103499303306062003216029946440914548934057825460614738568245117033384442252218600814932215757049838289233060646851068699774372794484331635985472442630 (-24227060416079479646113/5890625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3569874422848001592114529936894990079149259668311148713059284576707115261488965001544368721806769355411507982388863649476177614659133062333056817075529808794178319769270292104556527462798509284102053998439850589438040321643758913683003530398552320 (-775048709926267153275049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3568585229979425979212242173922851017590313079819335142151124672081071496571316411456102755589945859325145187159287383615462368402169666998476246691942992479842397965067325966372874022324196775151257917852766829626528546649260191831757751025143936 (-193692201343896106712577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3569445690357512285786118279355731145123945401499547188890074650571389803889341318607580007134681499953590851822763142485803260387051109902185380987069157507735203292865395534617131697780697617865793034721030227596392203834761134010602144691015939 (-387477806753535580125203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3570147759345886898961236573615390283427699158994365729567030145720573167865311615624599210764132751458511645809851055976536939396909295413448949810582393728858931208306821006122905210851520631359638214391547357571187848420686233331459719117820163 (-775108044382070482212241/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3568467393661869625540393294777830432412502918054058602755521681535630372858430792451929855720521086393974406458736940151619364632846516808231512852241962223070946176330770135536074429537042915114533527569203230529523247201007236816664424693780739 (-774743214701901065025049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3569550633444036352328629705769018013343530051915725295804691570959220548467294429768676107877549057674242527235902746813265885553922760893599513233562582850382723809808258066424932144641876217411315166218587270390053721806211044904108935521521794 (-193744603749855343031173/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3570293778443194659971592554621424063683254704706924149602335067125239484554801280294500516965511107201005439185660627808080881214483907723638739032548694872173107562264385549273761403674767004527045467092501723656158609916547039736927037138555136 (-193784935439453675112577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3568927851314777803185165602372280019878004766736901633078048655000660957057520290863978366008812876959617211470906701887213948170472771920288465061715292249422555079753949844305678762070588151329300300275448300622684957072268522958265152841171072 (-774843205235384064275049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_13 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3570718577847045859745134724727814266439458585187664383513282289616059825563009854171311235923428411036115510754921823156881129052234274943268423492676445117662152547785485264925855993916650960774343471516109778291941205288996921193149693824225539 (-155046394228494930977633/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560271_14 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3569783102306588709120155186265923007624591202378840323413295107288016710066649023862977103465779896104076032905588093862109783582359126529305089312033269665692707929500048033050095796254524221782110487807644941802195211373245257376943711106859138 (-3100115517864540961/754000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560271 : ChartTree 83 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560271_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560271_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560271_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560271_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560271_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560271_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560271_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560271_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560271_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560271 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560271_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560271.support (supportIndex_relativeHlawka320Band1BoxCap560271 0 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560271_through83 : ∀ j : Fin 19, ((model_relativeHlawka320Band1BoxCap560271.support (supportIndex_relativeHlawka320Band1BoxCap560271 64 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560271 : ∀ j, ((model_relativeHlawka320Band1BoxCap560271.support j).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560271 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560271_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560271 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560271_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560271_0_valid : leaf_relativeHlawka320Band1BoxCap560271_0.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560271_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_1_valid : leaf_relativeHlawka320Band1BoxCap560271_1.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560271_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_2_valid : leaf_relativeHlawka320Band1BoxCap560271_2.Valid model_relativeHlawka320Band1BoxCap560271 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560271_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_3_valid : leaf_relativeHlawka320Band1BoxCap560271_3.Valid model_relativeHlawka320Band1BoxCap560271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560271_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_4_valid : leaf_relativeHlawka320Band1BoxCap560271_4.Valid model_relativeHlawka320Band1BoxCap560271 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560271_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_5_valid : leaf_relativeHlawka320Band1BoxCap560271_5.Valid model_relativeHlawka320Band1BoxCap560271 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560271_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_6_valid : leaf_relativeHlawka320Band1BoxCap560271_6.Valid model_relativeHlawka320Band1BoxCap560271 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560271_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_7_valid : leaf_relativeHlawka320Band1BoxCap560271_7.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560271_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_8_valid : leaf_relativeHlawka320Band1BoxCap560271_8.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560271_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_9_valid : leaf_relativeHlawka320Band1BoxCap560271_9.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560271_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_10_valid : leaf_relativeHlawka320Band1BoxCap560271_10.Valid model_relativeHlawka320Band1BoxCap560271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560271_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_11_valid : leaf_relativeHlawka320Band1BoxCap560271_11.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560271_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_12_valid : leaf_relativeHlawka320Band1BoxCap560271_12.Valid model_relativeHlawka320Band1BoxCap560271 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560271_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_13_valid : leaf_relativeHlawka320Band1BoxCap560271_13.Valid model_relativeHlawka320Band1BoxCap560271 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560271_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560271_14_valid : leaf_relativeHlawka320Band1BoxCap560271_14.Valid model_relativeHlawka320Band1BoxCap560271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560271_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560271 : tree_relativeHlawka320Band1BoxCap560271.Valid model_relativeHlawka320Band1BoxCap560271 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560271_0_valid,leaf_relativeHlawka320Band1BoxCap560271_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560271_5_valid,leaf_relativeHlawka320Band1BoxCap560271_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560271_8_valid,leaf_relativeHlawka320Band1BoxCap560271_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560271_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560271_11_valid,leaf_relativeHlawka320Band1BoxCap560271_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560271_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560271 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560271.orders model_relativeHlawka320Band1BoxCap560271.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560271,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560271.orders model_relativeHlawka320Band1BoxCap560271.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560271.orders model_relativeHlawka320Band1BoxCap560271.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560271.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560270_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560271.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560271.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560271,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560271.signs i (model_relativeHlawka320Band1BoxCap560271.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560271 p (261/80 : ℝ) (523/160:ℚ) (523/363:ℚ) supportGridRelative523d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative523d160n64,support_relativeHlawka320Band1BoxCap560271,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560271 valid_relativeHlawka320Band1BoxCap560271
private def model_relativeHlawka320Band1BoxCap560272 : ChartReplay 64 117 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative523d160n64 (by decide) (523/363:ℚ) 52159740234366230465327009341275078742975869228851378802691545770505830774223459751422325055676633838151871255620004643536247883996616374604367929821020111159297346710850958469639335079486956395268240159703949314798528994217042486539975250174950217763210970329805190097773924135305182806270130955013234679914343284773189318186538520985352692360956864085863374367261914208710888974064560483874298548059523895764250809152066817334079376002836733078816120396167152414319124089267088032325535769368196509536832218141277810015542201518672552883651993438346969724715106773787498703950738294310068033467962526258529011280927485205373168206806606715263635613627105445114769057218637685165813585256452857545091121846359463980164289427717124093760899380185900957191820766288074671926218453575251206490752393737460005062548854246944857678767473861645987901541512956114576717618014392972393688935848394619151104434173073228460952768649960775956038716930982278495412950662883446944863384503035761195766323792868103716924798254555570592755508670065306009158832143434337647315273676977835038656497392321446440026293758305597993627206109043263214529427161913294145275352526620602867015441182376556670672659490979587481387732359671499555614865389984257097948277492972663132334233763673998722561803614892493577025126236858931496689583444749917975512967710114498174891879413626433351669010246933588999409335883503451808116860972897066652437579630798462343727760828158090148052911529344070714949610471634899147769228640389108586189983008052266261562918272267941261580311550282695669361681019825414681532768987329328139917107684896508629459930703373789686532306102199889763943456213867742144577061726426186151450524140081705376778032377968558038842409770604910540541550643779782305561452333404222074058983117491096610824254460723343830688251727580805572099684356523003145847866370018894137686210362755968479536856260928613884770973491309811378708423195163163446909392692261942963863166428956564251391255272223148381535838787636898108077400088818257789565707516044636498171325621322824164386533031256942430818256312109278819227855629956032541060662641138297672661849031806164435556317867471995603282118627494992159385943559871436928709157712671157507260176213406091660771834321297537618276872184209845682038597746221883848034833534740946757848807618049264801869380563688645177213147117441236771209364120287055886709799589597502205022929557750700578116476126498641776757125547044504674825526616079077607186767456811149142368498740448373091732188699498766372344953455395517927565169776863205029432389063492905245737872862104657817626370286732255080342148606064760851274641075763728274749238383454573132834332950021300152420852527713369482261617575661756007620217642529102452081286224147724704932359195654713164437767132258867433491524808784442494432299230128973193253086139343239117008723363680825329635811721597072859918204565879543949514501125331342402436237552171518111945466712618206857329510638302729775129031835994320618631251297481561758826043957 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560270_0,cap_relativeHlawka320Band1BoxCap560270_1,cap_relativeHlawka320Band1BoxCap560270_3,cap_relativeHlawka320Band1BoxCap560270_2,cap_relativeHlawka320Band1BoxCap560270_4,cap_relativeHlawka320Band1BoxCap560270_5,cap_relativeHlawka320Band1BoxCap560270_7,cap_relativeHlawka320Band1BoxCap560270_6,cap_relativeHlawka320Band1BoxCap560270_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560272_0 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569220254166432334434839092465069651062553699593138227648037310688841757318370579789810159208405014204765254162480250852235325566249291239660318565496742271977183050341754503259855514128245121091619880228877043039620597059585853505155037107736832 (-193726671049461979349923/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_1 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569145551567238806354799977805661170514417572301184477866178683059835444610572780260801889020582361686517845594969723799667119190202863702445997372745877535773016193992461791316650667223653654519502451052550954350498473052225654685923495259558144 (-774890452595466573325357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_2 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3570866107666373067920849245800460196936322409647537344980732651301065519290448824167420363980936804270580261685954722810315350923601542509315796253089530114858895727549034619083904115269101555879585547614160060126027747651399200490087852577804546 (-96908000337637094093827/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_3 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3568965124473580455786859150957319286106362484762618103266687274985813215305762479634231303677760561143337004756757675486054227014721225229025094634159438034685427777466332699492004973054746909296806797978544330195604713948846783331352702544400640 (-96856410437543857962577/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_4 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3568949991206449820391711604842204413146672644131293497325915043940510763406445390433992635098134305482814875079625693785059013927254452744935732701321031334285639480644192183333761960842239495068720794230605295120197043825409864896844221577842944 (-387424000093360084950203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_5 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3570763769272987090996830967362419254906002280111338850409582210095278645166702827474560892734668326747765834936817051542051108467738959190734334367704644357189545262021450517901933796916589104396970654587206680758803278478384383138375885043945730 (-775241783220422335725357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_6 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569179933516658277094007464675612753504265074935281956674484800295540658328588581606698121205196264362549623601692732710277861983294027612859583742978050014987063543078823513367155826602379614819724019200859754590274233169899300162258612370166016 (-774897916618153382724951/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_7 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3568832415358207451722523569141276946019460246964603147948442411338463016733769219224048654285936129644172644602675398621290121351296031314987446566354618221991930256360640179073741599449741019913599052411555083466640873121170277760711545795531010 (-7748224820079960049/1885000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_8 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3570770932179115945430224780205121712846145079048104552259868056155738985941141199898304382156785825992248366682290724426804962305350164966114117611344224198744164629346340730411699470302361016161113732964739796781971681439610345308966138956370180 (-775243329454420856625357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_9 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569371664978535163285024184676118720091931650791446673583850710583533149718868294184862668722085858737361262754887112997412554437564032527207404713130967345265282848843985387568068920320287268026891088890686768097732336751919785027595086579519744 (-15498791040678744257/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_10 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569210252144782751089605291853995665050715445289666263698879632954736909902909582500792059562219764871751087023426956986672914180886607702597459284282912328960915478846016192108941315588370240259696045837400944610405248763081671000712788534513922 (-774904504090395023362857/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_11 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569325145159093477531677689617972504808152016183918628112381642961612445197616980000893724386864958118493386140969126932488846605592572089465203504785313826959549713207547104959320964398306159815755178814355993174191475201336836064430653802959104 (-61994357761356335123/15080000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_12 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3569225463552707784792848850975454365609312747275097572317200042879374623055078918263273202297321437228751438791081452057552052482923159093545420851762902932179560893696582501926320294226342411187875972532808724533272811890319690466915982673858818 (-387453905377263742968799/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_13 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3564326061807354951098470191228673602654435021830888448728224392477751655936121676816082725804822719725700900813469223692174263750863077993249701869995131337556533250722367837861383374346766207640712051343588496238786585959654386414760870620770434 (-15476882249769159353/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_14 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3570793749291003390301230481296250443219031221987648558773837843186027549678767502698520388081655542053749457301568312612811592368466596178015522997488372745044671449105630199788466586780370185868102735994769136230437396556086880604108234455929095 (-775248290435769410164939/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_15 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3570866993262039594076971319703642069603998698895718698962349790283507462285964679033374864984777103147722761314705353612419950125964346209925661681897162536785647017947693779209532222750987851096539322118979575424894594791497263190321204757156100 (-15505283887446620921/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560272_16 : ReplayLeaf 117 9 := (decodeReplayLeaf 16 3562618763596292686141186756325083964419852399318658979769353642220612271716647096520042730301931251543629826779816306750343514874497817326523477354111447609315606458218628520985760510048465984492878764994048512743306190584134238001627428496355458 (-96684181203866561468827/23562500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560272 : ChartTree 117 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560272_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560272_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560272_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560272_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560272_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560272_14)
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560272_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560272_16)))

private def supportIndex_relativeHlawka320Band1BoxCap560272 {n : ℕ} (start : ℕ) (h : start+n≤117)
    (j : Fin n) : Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560272_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560272.support (supportIndex_relativeHlawka320Band1BoxCap560272 0 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560272_through117 : ∀ j : Fin 53, ((model_relativeHlawka320Band1BoxCap560272.support (supportIndex_relativeHlawka320Band1BoxCap560272 64 (by decide) j)).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560272 : ∀ j, ((model_relativeHlawka320Band1BoxCap560272.support j).witness).Valid supportGridRelative523d160n64 (523/363:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560272 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560272_through64 a
    rwa [hEq] at hValid
  by_cases ht117 : j.val<117
  · let a : Fin 53 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560272 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560272_through117 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560272_0_valid : leaf_relativeHlawka320Band1BoxCap560272_0.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560272_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_1_valid : leaf_relativeHlawka320Band1BoxCap560272_1.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560272_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_2_valid : leaf_relativeHlawka320Band1BoxCap560272_2.Valid model_relativeHlawka320Band1BoxCap560272 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560272_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_3_valid : leaf_relativeHlawka320Band1BoxCap560272_3.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560272_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_4_valid : leaf_relativeHlawka320Band1BoxCap560272_4.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560272_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_5_valid : leaf_relativeHlawka320Band1BoxCap560272_5.Valid model_relativeHlawka320Band1BoxCap560272 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560272_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_6_valid : leaf_relativeHlawka320Band1BoxCap560272_6.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560272_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_7_valid : leaf_relativeHlawka320Band1BoxCap560272_7.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560272_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_8_valid : leaf_relativeHlawka320Band1BoxCap560272_8.Valid model_relativeHlawka320Band1BoxCap560272 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560272_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_9_valid : leaf_relativeHlawka320Band1BoxCap560272_9.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560272_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_10_valid : leaf_relativeHlawka320Band1BoxCap560272_10.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560272_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_11_valid : leaf_relativeHlawka320Band1BoxCap560272_11.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560272_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_12_valid : leaf_relativeHlawka320Band1BoxCap560272_12.Valid model_relativeHlawka320Band1BoxCap560272 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560272_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_13_valid : leaf_relativeHlawka320Band1BoxCap560272_13.Valid model_relativeHlawka320Band1BoxCap560272 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560272_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_14_valid : leaf_relativeHlawka320Band1BoxCap560272_14.Valid model_relativeHlawka320Band1BoxCap560272 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560272_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_15_valid : leaf_relativeHlawka320Band1BoxCap560272_15.Valid model_relativeHlawka320Band1BoxCap560272 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560272_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560272_16_valid : leaf_relativeHlawka320Band1BoxCap560272_16.Valid model_relativeHlawka320Band1BoxCap560272 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560272) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560272_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560272 : tree_relativeHlawka320Band1BoxCap560272.Valid model_relativeHlawka320Band1BoxCap560272 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560272_0_valid,leaf_relativeHlawka320Band1BoxCap560272_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560272_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560272_3_valid,leaf_relativeHlawka320Band1BoxCap560272_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560272_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560272_6_valid,leaf_relativeHlawka320Band1BoxCap560272_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560272_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560272_9_valid,leaf_relativeHlawka320Band1BoxCap560272_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560272_11_valid,leaf_relativeHlawka320Band1BoxCap560272_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560272_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560272_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560272_15_valid,leaf_relativeHlawka320Band1BoxCap560272_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560272 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(523/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560272.orders model_relativeHlawka320Band1BoxCap560272.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560272,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560272.orders model_relativeHlawka320Band1BoxCap560272.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560272.orders model_relativeHlawka320Band1BoxCap560272.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560272.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560270_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560270_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560272.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560272.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560272,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560272.signs i (model_relativeHlawka320Band1BoxCap560272.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560272 p (261/80 : ℝ) (523/160:ℚ) (523/363:ℚ) supportGridRelative523d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative523d160n64,support_relativeHlawka320Band1BoxCap560272,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560272 valid_relativeHlawka320Band1BoxCap560272
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (261/80 : ℝ)≤p) (hb : p≤(523/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560270 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560271 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560272 p ha hb X h he ht

#print axioms solution
