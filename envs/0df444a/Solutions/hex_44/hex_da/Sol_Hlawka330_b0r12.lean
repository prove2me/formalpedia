-- Prove2me | solution 1 for Hlawka330.b0r12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:55.267725+00:00
-- url     : https://prove2.me/submissions/72e06536-03aa-4661-a801-c37eb32c1d2a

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

def gridExponentsRelative53d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224571486363, 10224571486366), (10450642030698, 10450642030701), (10678198698519, 10678198698522),
  (10907228858977, 10907228858980), (11137720173358, 11137720173361), (11369660584175, 11369660584178), (11603038304822, 11603038304825),
  (11837841809744, 11837841809747), (12074059825099, 12074059825102), (12311681319877, 12311681319880), (12550695497451, 12550695497454),
  (12791091787525, 12791091787528), (13032859838468, 13032859838471), (13275989510000, 13275989510003), (13520470866213, 13520470866216),
  (13766294168913, 13766294168916), (14013449871254, 14013449871257), (14261928611658, 14261928611661), (14511721207994, 14511721207997),
  (14762818652018, 14762818652021), (15015212104035, 15015212104038), (15268892887804, 15268892887807), (15523852485636, 15523852485639),
  (15780082533711, 15780082533714), (16037574817571, 16037574817574), (16296321267801, 16296321267804), (16556313955884, 16556313955887),
  (16817545090215, 16817545090218), (17080007012265, 17080007012268), (17343692192907, 17343692192910), (17608593228866, 17608593228869),
  (17874702839314, 17874702839317), (18142013862583, 18142013862586), (18410519253008, 18410519253011), (18680212077880, 18680212077883),
  (18951085514506, 18951085514509), (19223132847383, 19223132847386), (19496347465463, 19496347465466), (19770722859520, 19770722859523),
  (20046252619609, 20046252619612), (20322930432601, 20322930432604), (20600750079821, 20600750079824), (20879705434747, 20879705434750),
  (21159790460800, 21159790460803), (21440999209197, 21440999209200), (21723325816882, 21723325816885), (22006764504516, 22006764504519),
  (22291309574545, 22291309574548), (22576955409311, 22576955409314), (22863696469243, 22863696469246), (23151527291088, 23151527291091),
  (23440442486204, 23440442486207), (23730436738912, 23730436738915), (24021504804884, 24021504804887), (24313641509590, 24313641509593),
  (24606841746792, 24606841746795), (24901100477077, 24901100477080), (25196412726437, 25196412726440), (25492773584892, 25492773584895),
  (25790178205146, 25790178205149), (26088621801294, 26088621801297), (26388099647552, 26388099647555), (26688607077034, 26688607077037),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative53d16n64[i.val]!⟩

theorem supportGridValidRelative53d16n64 : supportGridRelative53d16n64.Valid (53/37:ℚ) (53/37:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0120_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_0_valid : cap_relativeHlawka330Band0Box0120_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_1_valid : cap_relativeHlawka330Band0Box0120_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_1) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_2_valid : cap_relativeHlawka330Band0Box0120_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_3_valid : cap_relativeHlawka330Band0Box0120_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_4_valid : cap_relativeHlawka330Band0Box0120_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_5_valid : cap_relativeHlawka330Band0Box0120_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_6_valid : cap_relativeHlawka330Band0Box0120_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0120_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0120_7_valid : cap_relativeHlawka330Band0Box0120_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0120_7) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0120 : ChartReplay 64 116 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 695529187154027028937083499283750978508468661412964824536335182621926965188763640698167861245089135163727556135009532373888834254456097403875076301654355645039736656883822285131608924498074734508607732041597624643051561462086813406340266343670194504575345146472060085456764075054075460685315160903519215301476658779650818834832833608353309855068830540862280824589328408998259114178456270071703945134644260938868352600451164829677701155420215784052416703156687878603024221321524282092320645659652377931455002762555741633887061095008512799931026188656536556104152023270171473158444559837891316390364328590362843799738466446547763947781316872789520411149012287326702766774246009510213067780866174162424495461906046615616826035237542799323490200717047511979490490431053730528742899514041253736642006148195954986463339970784450037485833242356692057917620621934995703468283637781100092147156278432082125152063635155201352175336741767998600763460180418798298301019769501348228444331952830845741807828847277340024284261856353946019905264326162059811149690580378632456379611117294302425902476930775068576965243516459672515593988653746257576739325131688037735984801502927115189236490041559177334162406128917795062747846579269648283571174142589591123625332977751755268910449207001757693952051318511452798774740997805121093583193459861530592750236895756294717594242854553788427376638231178996900650737022046974514919227344198240640748342120478106562905849432434363524993754390323461446533275153617720936223805761969717815988792814369415574327405929069108219436018536397723123588711365931222969607170524802422724427954299653026391255095782434233598366045910310829121831373489973600419399504519670167176124916669935694937681990475684467599242897695160763669868171153336219099122298192556787959990121635026720266005286701922530737628992554981886258772084520982718025414975031152580731967112369701282570214959189604783061991740145095838240040904196248291607010117405607989921086080626605074183637365240551478241152058485657421774656360342261849565223992295304946859018999937532244174734180293430646562324142804346240387404829536362135921673077561609643917821154373995469716625429324299266226233689312384290605365485169355212073592604267055839110568453635596471796243486459577827103139403082303757243878712406778737590764174510826472676068024381143766336363677709801122497384707522406419485884398371333204132479763674660117925940916411499977073099117623542425308783330283187322343748100178488728571805981284819358514604620349320055516542658436994143637405589288873569542975484411779174177558215206662964838037132146845678953587502321482226258183305744964262877620705815282500467002969985590631940685416541610438368988362873375802500494484358167146631137036369197246812186449499378787851854232835245554003123984738138070654942390587038388822736199082551322786492495620675726481184586768077644589748867949930862010105024869307301337023061873217328546196017009989931361113996215713571946637354262726874890769928624095414091 j.val
  caps := ![cap_relativeHlawka330Band0Box0120_0,cap_relativeHlawka330Band0Box0120_1,cap_relativeHlawka330Band0Box0120_2,cap_relativeHlawka330Band0Box0120_3,cap_relativeHlawka330Band0Box0120_4,cap_relativeHlawka330Band0Box0120_5,cap_relativeHlawka330Band0Box0120_6,cap_relativeHlawka330Band0Box0120_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0120_0 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640719211034898145412377251848249936180430150061950980954730411364283760662278780016641813890630792774330054332951998057153797140031075779773486932545811084855014787405022894635675607621666574290538515917649834978164478166229559762798780807807232 (-2096630462282416911/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_1 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640667820439289066003948243803123096580769977617736547759433799845886082048325653078920517374109196836433393197266098469812109985186280316866013528813274711430468935592325451357159143494503764666235320309300478594206022667779303978620661593632896 (-2096600865492092139/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_2 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640392165764510856273765005218648797676447470509860673244152837078839317632302998187177059695213802545890615270936516147377421183336629449853201871309938731339955559538812142622569474491284205679366630435823561983802389887482436356911594343661824 (-1048221069770114613/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_3 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640471140060450357125487554806295647349869462222676400520962726853639855412281445391658795297703680631278499865091281059565281727283346295580277687837704159617243193975808047161164519211240689555957532003666999330693352313342955113738686811996291 (-20964875833304247/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_4 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3642020541773496886973111465309192065031556838535454776446463582664762311472064903442384888622629906995620977344770565444825333812120287232996110851032811299663330767615998486166677712940969621532996952067044829557267359960607398840698833640128643 (-2097379868957767647/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_5 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640118204140272882525409315872583752995032783624446324075878107594437276990795752139053966545658461231116506036394349559758446158104857664321231533600679496764793835478430946289468707671822168487814960759424168574547562137408890520043436423364739 (-2096284334479665363/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_6 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640125679609577713817339130496878415889470188841542150137658970682198192352813220114172655259511144659858652188378154853367286357977828232533359614351056379328647227565902132765358381339098587150210709491019036426984743338826492872637299063480451 (-2096288671119222039/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_7 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3641884160040799388185650793387300482627255122079586742557531953700482566641980798294142585679668474863668993644027715395596608403122180426005298390448361270907121364111649905239180105020229324041481598941585246550999650942793281024524996867043459 (-2097301344865881609/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_8 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3630016422743772948262599814984958940098104874549231998513755277657352064285534883167829483381190323225940244885245129599232380109227847252835391058384562794371368121993010509918297882862681424292578233152091700689343291125675368879853172117053571 (-1045233439272185367/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_9 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640685923056597175774391862291359116173060105938536816828599778639810434475272342583774802060565897814289312510736341811557825829585099090236251351500691023374432457406334832763764324554719313417069395002794062338845392661913391129687189197389953 (-41932225522590447/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_10 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640448140620042766790261649963957863833012908489086359517117478953085587932803065634498665149435273002023048124704159087911643192983578384095965839966210895754321932674567872009956520705293907043408830352555174743569754820780195408795868429131905 (-2096474367376734489/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_11 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640092131161962876895246755122538569221955049445289007797331543593039016693086233954762498557138341120174185076829480188669385808677269286792620385792206620589808702696370805522263159839422423274524674071580998707041595377641822770486836241891457 (-2096269291594404201/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_12 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640895496666467618336245394660167704912939590655074238716214661823965325014709630441521673950222211526630791488519428817046585003843127489318279665507572151896899857129882464244345557685444868257082097872813368408731577889634280075173722415333639 (-2096731960877262561/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_13 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640755598598034030667890357001636396307878539647227247785478851593400418266709704794267707479350435297451637065701687609611448937067504870601102090882156053603701790767332833325766986419366794780736209945285705080537370645347286978563950206157063 (-1048325702322486171/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_14 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640874242370462782066575550734130799714611829639140297675074609845658672479616672718984463258591875806053368082406188310200413189940663647777639321772390907920901933926756228262843422307778352803028466054073012267681833528899975961990476446466311 (-20967197301575967/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_15 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3641999000961246448720531308340143099640043565900599559299894553922955232309408335040741332632811254529991779968851562989178837437012687253778733415476735114911891672349404481386006604035510313250906386467649127599958101691671034166297434706735233 (-262170931964865573/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_16 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640995386648303995655347271856590014420526987490036054069525149321093671841795055822687241313678477543335266977967440728128868734856163974555402017908268124473553637008202889257621643025317553966841085272312723943174599927540004331124557288210695 (-1048394734213788021/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_17 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3640842413020318939982232015731841401083470842192585142609226580987609798800528337601595338996317394100985163506629786352282609509006937660130082157002672118040040408890221435064507293777812961475010987527145954672685121333512542478195505674486023 (-1048350706156045263/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0120_18 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 3639410665296308309188027053099184524339854218606749154226147467135165278299242218037824697832161006556674702899504670400711352138921743408928705804339440785280313555448202040084166726184678683798047911843110800132255560770549245360919868222898438 (-1047938434835834907/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0120 : ChartTree 116 8 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0120_0)
              (.leaf leaf_relativeHlawka330Band0Box0120_1))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0120_2)
              (.leaf leaf_relativeHlawka330Band0Box0120_3)))
          (.leaf leaf_relativeHlawka330Band0Box0120_4))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0120_5)
            (.leaf leaf_relativeHlawka330Band0Box0120_6))
          (.leaf leaf_relativeHlawka330Band0Box0120_7)))
      (.leaf leaf_relativeHlawka330Band0Box0120_8))
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0120_9)
              (.leaf leaf_relativeHlawka330Band0Box0120_10))
            (.leaf leaf_relativeHlawka330Band0Box0120_11))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0120_12)
              (.leaf leaf_relativeHlawka330Band0Box0120_13))
            (.leaf leaf_relativeHlawka330Band0Box0120_14)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0120_15)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0120_16)
            (.leaf leaf_relativeHlawka330Band0Box0120_17))))
      (.leaf leaf_relativeHlawka330Band0Box0120_18))

private def supportIndex_relativeHlawka330Band0Box0120 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0120_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0120.support (supportIndex_relativeHlawka330Band0Box0120 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0120_through116 : ∀ j : Fin 52, ((model_relativeHlawka330Band0Box0120.support (supportIndex_relativeHlawka330Band0Box0120 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0120 : ∀ j, ((model_relativeHlawka330Band0Box0120.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0120 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0120_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0120 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0120_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0120_0_valid : leaf_relativeHlawka330Band0Box0120_0.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0120_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_1_valid : leaf_relativeHlawka330Band0Box0120_1.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0120_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_2_valid : leaf_relativeHlawka330Band0Box0120_2.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0120_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_3_valid : leaf_relativeHlawka330Band0Box0120_3.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0120_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_4_valid : leaf_relativeHlawka330Band0Box0120_4.Valid model_relativeHlawka330Band0Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0120_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_5_valid : leaf_relativeHlawka330Band0Box0120_5.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0120_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_6_valid : leaf_relativeHlawka330Band0Box0120_6.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0120_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_7_valid : leaf_relativeHlawka330Band0Box0120_7.Valid model_relativeHlawka330Band0Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0120_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_8_valid : leaf_relativeHlawka330Band0Box0120_8.Valid model_relativeHlawka330Band0Box0120 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0120_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_9_valid : leaf_relativeHlawka330Band0Box0120_9.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0120_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_10_valid : leaf_relativeHlawka330Band0Box0120_10.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0120_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_11_valid : leaf_relativeHlawka330Band0Box0120_11.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0120_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_12_valid : leaf_relativeHlawka330Band0Box0120_12.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0120_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_13_valid : leaf_relativeHlawka330Band0Box0120_13.Valid model_relativeHlawka330Band0Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0120_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_14_valid : leaf_relativeHlawka330Band0Box0120_14.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0120_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_15_valid : leaf_relativeHlawka330Band0Box0120_15.Valid model_relativeHlawka330Band0Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0120_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_16_valid : leaf_relativeHlawka330Band0Box0120_16.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0120_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_17_valid : leaf_relativeHlawka330Band0Box0120_17.Valid model_relativeHlawka330Band0Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0120_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0120_18_valid : leaf_relativeHlawka330Band0Box0120_18.Valid model_relativeHlawka330Band0Box0120 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0120) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0120_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0120 : tree_relativeHlawka330Band0Box0120.Valid model_relativeHlawka330Band0Box0120 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0120_0_valid,leaf_relativeHlawka330Band0Box0120_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0120_2_valid,leaf_relativeHlawka330Band0Box0120_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0120_4_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0120_5_valid,leaf_relativeHlawka330Band0Box0120_6_valid⟩,leaf_relativeHlawka330Band0Box0120_7_valid⟩⟩,leaf_relativeHlawka330Band0Box0120_8_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0120_9_valid,leaf_relativeHlawka330Band0Box0120_10_valid⟩,leaf_relativeHlawka330Band0Box0120_11_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0120_12_valid,leaf_relativeHlawka330Band0Box0120_13_valid⟩,leaf_relativeHlawka330Band0Box0120_14_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0120_15_valid,⟨leaf_relativeHlawka330Band0Box0120_16_valid,leaf_relativeHlawka330Band0Box0120_17_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0120_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0120 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0120.orders model_relativeHlawka330Band0Box0120.signs := by
    simpa only [model_relativeHlawka330Band0Box0120,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0120.orders model_relativeHlawka330Band0Box0120.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0120.orders model_relativeHlawka330Band0Box0120.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0120.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0120_0_valid
    · exact cap_relativeHlawka330Band0Box0120_1_valid
    · exact cap_relativeHlawka330Band0Box0120_2_valid
    · exact cap_relativeHlawka330Band0Box0120_3_valid
    · exact cap_relativeHlawka330Band0Box0120_4_valid
    · exact cap_relativeHlawka330Band0Box0120_5_valid
    · exact cap_relativeHlawka330Band0Box0120_6_valid
    · exact cap_relativeHlawka330Band0Box0120_7_valid
  have hExtra : model_relativeHlawka330Band0Box0120.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0120.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0120,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0120.signs i (model_relativeHlawka330Band0Box0120.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0120 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0120,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0120 valid_relativeHlawka330Band0Box0120
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0120 p ha hb X h he ht

#print axioms solution
