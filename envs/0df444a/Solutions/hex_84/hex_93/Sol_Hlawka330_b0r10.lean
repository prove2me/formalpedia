-- Prove2me | solution 1 for Hlawka330.b0r10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:49.801941+00:00
-- url     : https://prove2.me/submissions/aa106e75-1c19-4a7b-8b34-9734320cbffd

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
private def cap_relativeHlawka330Band0Box0100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_0_valid : cap_relativeHlawka330Band0Box0100_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_1_valid : cap_relativeHlawka330Band0Box0100_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_2_valid : cap_relativeHlawka330Band0Box0100_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_3_valid : cap_relativeHlawka330Band0Box0100_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_4_valid : cap_relativeHlawka330Band0Box0100_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_5_valid : cap_relativeHlawka330Band0Box0100_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_6_valid : cap_relativeHlawka330Band0Box0100_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_6) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0100_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0100_7_valid : cap_relativeHlawka330Band0Box0100_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0100_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0100 : ChartReplay 64 130 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 187682617812655053328233315589672861305111857601534591094636234528503904009409328421763801892297104559378026391319625468247719236237487120057783500256884662361029635738297717298244903230270174720090899141327465172953199921529934996114346716566880356098186713283259465135787339554742284110356484424299186439200825069216031631498290745628613388646973781687539735665302093700983009956080743461602200323563792377316029399201236271723656965069669604728382214234492905511715381164455953003632069650992765810935504326000553419766435691725565774482454265192540990019031864539656855215158386691466092561911597917215577122327127225641001493315397507888272458868384899797751977227558170255966937901538321727503872922199728136599188869390325288298898880708421580037146278814805454458985254167438378227805399794058106819845348781748965404710278478528915422930894441176486592768695135789114691482360498670758346878209599357538796640527814413902966937360094195655491123430904924073637120054845679157806128354228276069343255887096683650965226090426287456478692222530587436431465812833453374749344386789075073381447515675539810921296168882146514347031181714603572439979670555228803654122790191846823849863363195122197612829620614494544796852122976745709254305328949855200906230411175062559786084114685849716604187513721932475976140220475678777077540757166350788678291299946237838149418647836001179416469646978801788875687842891366288847138076929875600109803948127160003241554891329687542690871324971899606489934944609501695699744440254072601930923340793082654570260451815952472480906402779542465467801767329543897354851149617362093459906468324288298716641075619804255911176226948047644092544310233665148879434699032281709036716012375836068933477216226175997672584824320126314171986442993380740878633513508364359079456397874092086033985843466657867373178664478174895376402714452030353172189061219831781200135308210511673643162982423698710778545001354229976621877048023251575007101393595527781769042428357748773142226969722520436470496050150490856795622922159836897438266798322381501018876263527514796089171920087708070871511945744612512505661635852085876461896287305583123055127812092848078758503758225323934343252140459357627617085242545666486436543845322300394897387448292521217200114474585679356432383342815666037675724401830117879951142430918556463024037288113635570483690054514287078707696452964843806201775737340332252596462011990807926443159213881394332837830615942773719503502897716660533867047474069299495138953463656856092930582006667074351951162384556198223591428357566153326609582560558473995599407419595850461186445241134033546082482485864024337899997858239064069815078755064946127036682744641239829422767013098903126693418668654419025826033864724682390601969116585492749241059157082361165228908011956104760669364881827230742364861514115683014707868870946169400710237642012635381636950329534772324795793037734368933357303407329873055626011259525847287868217445814447339224330326473400710226204587210975072632599163254264720302325977113277451848046157902159935453165719802166236586700812686455978909642738712765198459053368477383862424107362830178754992859995749079309823539012477305501075853191112368992294217518334179898459021851620965313277090148069452136582972649751080773789497596851504665730509509480354719528497255160241722527512272140937963767503442289015652538078 j.val
  caps := ![cap_relativeHlawka330Band0Box0100_0,cap_relativeHlawka330Band0Box0100_1,cap_relativeHlawka330Band0Box0100_2,cap_relativeHlawka330Band0Box0100_3,cap_relativeHlawka330Band0Box0100_4,cap_relativeHlawka330Band0Box0100_5,cap_relativeHlawka330Band0Box0100_6,cap_relativeHlawka330Band0Box0100_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0100_0 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641054773651847141990932237240682130585914207739465035946305503169399235798159239844167417864490265720076576887207216405211995147454393712160929990129445099619502502205858892976552578966015237058947019006190745547941610974519426099939763747688577 (-2096823692192333511/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_1 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640682094157683911879836036094382899512365092176919605308471983821354014489184877125546686628572490408437280936203362419749404179042978093032478124604286546591596112694718105502246585200766862022347048221167598390519616722551943992087791961362561 (-524152270930781919/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_2 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640494842768005080627802337819251679653127255403396097604292314619083198001050086476280193677937170859921723973494134158562420765749763442014645162113726826958733943043956027447281104108292216528125981242528805566419725411936689341940639832387713 (-2096501302612490757/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_3 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640377657623733481192881481941767794664473164543526906793607161959821413855886126639713363186678411243536222781338663275203347936231374700023647247046076709185989052423139733866279182784851045318571019425729212921332037114585375980650614469222529 (-419286750561646557/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_4 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640316811992032785996135528557895820396187525178047696043877783619588337054432557958391384869174906861066710700729527422670526813274302684583598780652254829957936432893200133818150529803318720631238893240117431263721344754443948854565877609132161 (-524099681151824151/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_5 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3639959317858863758233669348187244724730323602872696233603541736296723591327585593282070479234306365329400217022575339042768972908256652723181719568423793182276894435691080614891678003578513975082676259307359135393031969375383705033562534140338305 (-262024108103500923/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_6 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640367108616524488719145719259029649226295749610413998652153836417145776653867744879050958685131330909145946600774083348049463621015181653074485638639726659420904831147882078307817395748949132920326290150333306584573392872382339602825302015197313 (-419285545173618603/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_7 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640134796035560627004594470537444310329759910463517063047537027009390285093702823859494768867541340168771704878268512265918974420263513267575616802733037055110881189880821281858278103827452705584377305896396897238422633286539685305014546160668801 (-2620367365026813/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_8 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641853398614841364068104428577106032059431204290098873229447971425589490631879294372770769274050864731759838300033307064701119817452625838168182470924359549046750599043621327357793189133640566659857137688481468851266293129907070362203317961351297 (-419456730616519953/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_9 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641520544878755798812247416907924725467961102577602848731603037877676670505324219417066431434978156356053302795308618715703514862027815790712276458949250707787114820414380690700658138558372189597947012100282479862397562520258404457057355366039810 (-2097091965285165993/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_10 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3639974581360651903540333607254622534896554528224036499114417706729459873143992562238529685160759255522370259098589371395923114734592694617408118677340697454430295245036251951520616008620321119022745731353059641730429395478976703818386755727556866 (-419240322031379613/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_11 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640730072605283024301947070743962380670532191295314832050307470398756136042553044437635432222587270658537874825465707369637675114356710000330677095201509865234577577992755757336933012499023569308057838203795339776814325842236322348160713457041666 (-2620795860607179/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_12 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3639150222029455627705867441419797316775110221049788928219284164064379785933005732898320436433807358872950046989729758858450782459692308733264447320239488551959919226813663001674143754441681987943847701459715201437813242100731984732366479439331586 (-41914537258557789/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_13 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641065791503819685659741553543357790780294600600814742711993790226836436270781024863547357187041487812887597135290442980322066801750837556834432217654564155623234373444146974391006623821162644702748034135994643229705616192138328134958612850679938 (-10484150217296481/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_14 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3639551240584958168346672160870112095455153039170644849222019872534359340179385384930761448559595687509808105481509181121459649310115752406060013704302607413406696670374125797792588718256214950755453620277357100039922654493454788521711602787872898 (-65498681448335751/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_15 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3640778598038441256483609336624744180305724589549678081643874803173450961991191029622759431054067600458268822219444796292903862986363331383181078209888754711920163746070644172169473262190494149248790154149955042554614355859776171212901993857319173 (-524166161894922183/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_16 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3639115970314692834027280343527514915836801275097924105782496583159541009447513773950740274012933038986176324888005004421311366366306547062211357190885425607048938833899464147470527611178954129635584440317174171424654319887255693731985675780260101 (-2095707159063375093/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_17 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641908149264598397815513170034195903721594900272410905972494431338190158525928547230061378416941864623358936651977579715014527724039289927974273857568372433902557044483430226888570890129728732876150902986794076877073379839030605824793061141676290 (-2097315102033187413/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_18 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641143229030808438309885194870271431591029146121597670810298757222660960881446545867536039611990293463212553732111334071780824804595875831221149148898571961880655114453469821675244526995136007854956941004231876241227712185688352425116440817991938 (-4193749217488569/1000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_19 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641488897857131012959027506073596989979826966811556082227070294639743202608249836702144438014926189329685940637813235250562934554049879837837282786562063997998840293878170857529004226145872024117051367573302971910996437724362040165490249569448066 (-2097073727025353607/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_20 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641063759843172311536355607760996737015080985963867355913050977259978590412229734849139934407169299111461554217205903202596919771906986704038138615060161061132650899964615583278710722478209080480695340837585267826975295905564323904950830899560709 (-419365778726999787/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0100_21 : ReplayLeaf 130 8 := (decodeReplayLeaf 16 3641186779500072988710869011309538513330003329760546407096522360590278822665098958370546384448493367120033394223381740165647039644647902390760404679519572651655654116800408824014982307183167406288699728575885542421105734629183526821901959543554311 (-524224932850864677/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0100 : ChartTree 130 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0100_0)
              (.leaf leaf_relativeHlawka330Band0Box0100_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0100_2)
              (.leaf leaf_relativeHlawka330Band0Box0100_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0100_4)
            (.leaf leaf_relativeHlawka330Band0Box0100_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0100_6)
            (.leaf leaf_relativeHlawka330Band0Box0100_7))
          (.leaf leaf_relativeHlawka330Band0Box0100_8)))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0100_9)
              (.leaf leaf_relativeHlawka330Band0Box0100_10))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0100_11)
              (.leaf leaf_relativeHlawka330Band0Box0100_12)))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0100_13)
              (.leaf leaf_relativeHlawka330Band0Box0100_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0100_15)
              (.leaf leaf_relativeHlawka330Band0Box0100_16))))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0100_17)
            (.leaf leaf_relativeHlawka330Band0Box0100_18))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0100_19)
            (.leaf leaf_relativeHlawka330Band0Box0100_20)))))
    (.leaf leaf_relativeHlawka330Band0Box0100_21)

private def supportIndex_relativeHlawka330Band0Box0100 {n : ℕ} (start : ℕ) (h : start+n≤130)
    (j : Fin n) : Fin 130 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0100_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0100.support (supportIndex_relativeHlawka330Band0Box0100 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0100_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0100.support (supportIndex_relativeHlawka330Band0Box0100 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0100_through130 : ∀ j : Fin 2, ((model_relativeHlawka330Band0Box0100.support (supportIndex_relativeHlawka330Band0Box0100 128 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0100 : ∀ j, ((model_relativeHlawka330Band0Box0100.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0100 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0100_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0100 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0100_through128 a
    rwa [hEq] at hValid
  by_cases ht130 : j.val<130
  · let a : Fin 2 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0100 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0100_through130 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0100_0_valid : leaf_relativeHlawka330Band0Box0100_0.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0100_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_1_valid : leaf_relativeHlawka330Band0Box0100_1.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0100_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_2_valid : leaf_relativeHlawka330Band0Box0100_2.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0100_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_3_valid : leaf_relativeHlawka330Band0Box0100_3.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0100_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_4_valid : leaf_relativeHlawka330Band0Box0100_4.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0100_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_5_valid : leaf_relativeHlawka330Band0Box0100_5.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0100_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_6_valid : leaf_relativeHlawka330Band0Box0100_6.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0100_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_7_valid : leaf_relativeHlawka330Band0Box0100_7.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0100_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_8_valid : leaf_relativeHlawka330Band0Box0100_8.Valid model_relativeHlawka330Band0Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0100_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_9_valid : leaf_relativeHlawka330Band0Box0100_9.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0100_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_10_valid : leaf_relativeHlawka330Band0Box0100_10.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0100_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_11_valid : leaf_relativeHlawka330Band0Box0100_11.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0100_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_12_valid : leaf_relativeHlawka330Band0Box0100_12.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0100_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_13_valid : leaf_relativeHlawka330Band0Box0100_13.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0100_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_14_valid : leaf_relativeHlawka330Band0Box0100_14.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0100_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_15_valid : leaf_relativeHlawka330Band0Box0100_15.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0100_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_16_valid : leaf_relativeHlawka330Band0Box0100_16.Valid model_relativeHlawka330Band0Box0100 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0100_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_17_valid : leaf_relativeHlawka330Band0Box0100_17.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0100_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_18_valid : leaf_relativeHlawka330Band0Box0100_18.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0100_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_19_valid : leaf_relativeHlawka330Band0Box0100_19.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0100_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_20_valid : leaf_relativeHlawka330Band0Box0100_20.Valid model_relativeHlawka330Band0Box0100 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0100_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0100_21_valid : leaf_relativeHlawka330Band0Box0100_21.Valid model_relativeHlawka330Band0Box0100 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0100) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0100_21 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0100 : tree_relativeHlawka330Band0Box0100.Valid model_relativeHlawka330Band0Box0100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0100_0_valid,leaf_relativeHlawka330Band0Box0100_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0100_2_valid,leaf_relativeHlawka330Band0Box0100_3_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0100_4_valid,leaf_relativeHlawka330Band0Box0100_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0100_6_valid,leaf_relativeHlawka330Band0Box0100_7_valid⟩,leaf_relativeHlawka330Band0Box0100_8_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0100_9_valid,leaf_relativeHlawka330Band0Box0100_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0100_11_valid,leaf_relativeHlawka330Band0Box0100_12_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0100_13_valid,leaf_relativeHlawka330Band0Box0100_14_valid⟩,⟨leaf_relativeHlawka330Band0Box0100_15_valid,leaf_relativeHlawka330Band0Box0100_16_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0100_17_valid,leaf_relativeHlawka330Band0Box0100_18_valid⟩,⟨leaf_relativeHlawka330Band0Box0100_19_valid,leaf_relativeHlawka330Band0Box0100_20_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0100_21_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0100 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0100.orders model_relativeHlawka330Band0Box0100.signs := by
    simpa only [model_relativeHlawka330Band0Box0100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0100.orders model_relativeHlawka330Band0Box0100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0100.orders model_relativeHlawka330Band0Box0100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0100.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0100_0_valid
    · exact cap_relativeHlawka330Band0Box0100_1_valid
    · exact cap_relativeHlawka330Band0Box0100_2_valid
    · exact cap_relativeHlawka330Band0Box0100_3_valid
    · exact cap_relativeHlawka330Band0Box0100_4_valid
    · exact cap_relativeHlawka330Band0Box0100_5_valid
    · exact cap_relativeHlawka330Band0Box0100_6_valid
    · exact cap_relativeHlawka330Band0Box0100_7_valid
  have hExtra : model_relativeHlawka330Band0Box0100.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0100.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0100.signs i (model_relativeHlawka330Band0Box0100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0100 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0100 valid_relativeHlawka330Band0Box0100
private def cap_relativeHlawka330Band0Box0101_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0101_4_valid : cap_relativeHlawka330Band0Box0101_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0101_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0101 : ChartReplay 64 57 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 245230365813197782348136795166630697240460148323983761073487224667602406371330143185000029709822488607951971568281211737899681998411508334871895549824563356429830022453620025760491104335119871080221814760389716037667095942794412474675009006490595934493943278703857338758993151820197007003746284260208164613885168517406305848357093419156486806033198661587408780726615646155338939340892716243796869669339643195556100138192316891911438636812589994157754649423861329277584510480644508026332980517057366219858179258666075828551713350065086740599399274454730683974008708951449810524301291945100532792343407066076410525049222637379417900800959515937956132051866584526563134618188795491622781563329769287237535871043751396094384058602672155277102709570633696606806461579584977847162379227896801137810520853627527524358404433193800972972335218595039647926083495350872540352813835688008388912078800203532152448996412621569500400464651537391465854405798942022558215041996863595448146459179599913617111140692564437825640837943041451644943161821316049185723566301837913865022279882443611522914191616412587834027359449504732255607138103434971039931423434823263598005014901496676427753100659877151612257775215698421366663035184361472885329766767424355315793737527932585355075499533656795725524315062408075927407847188124068356224811110484931248359912217080327268351620093048886693313175486521357485870086513549396115696848283913889153988510931850701716946839035196651519236355628337379003419 j.val
  caps := ![cap_relativeHlawka330Band0Box0100_3,cap_relativeHlawka330Band0Box0100_0,cap_relativeHlawka330Band0Box0100_2,cap_relativeHlawka330Band0Box0100_6,cap_relativeHlawka330Band0Box0101_4,cap_relativeHlawka330Band0Box0100_5,cap_relativeHlawka330Band0Box0100_7,cap_relativeHlawka330Band0Box0100_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0101_0 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3641122599861156167488167553952927740044183682750206717632327495810727564992365814246766704931395462898002186695747554799094713594951912893950148545875425499812605279863905196870423315919245722510208303920414043074940130136400449484076811395694848 (-2096862752067221489/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_1 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3640610413002530617903689312582051357577189762400174079086469217421253148770427385112327056136710755620258227165736225735798643560262219335170260518482625990822932846596720676270151603806287107887170411617622541353921654633659368161437236196442368 (-41931355856734461/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_2 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3630001992743789786780605328002782657284684570382929855793526481182701596120904012347650600608293386582043648890821145262764186546046164817957386883845043660058309164499945117237486350864929584280578207115235412524267249188880580453124222012166272 (-41809171720606869/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_3 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3641481682857139650688044318701885758594309430899621766420466900576508452747847479471738600790379263808068146926083900709276544035779241611459117872730532474480021776271156047780457688987398784530149037948654938575680648200483990397504501609300224 (-419413911958458387/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_4 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3640397896089413774012613721106958638809325397293415902619833630445822678716114116825859219166285019544298608239219675378826884443368333052646409951009558975270984047741678471337559999674462691403961241257102888317063871686430827693115852841976064 (-1048222699162152383/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_5 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3640202023165448036637301288583416337764895613108311039880872121668030382094114970749570879643544667936971254737107161559930195500125333122387780136076119173066897138358760024111238388539918535797936201697987448721535045263654597480216047047049472 (-2096332607831270169/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_6 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3637094233548029857423642238128199933193411528087497733667642290067323628938429879454922926475348881677041814946393032919774221308146295455804558533196049924086753813985648515907190720451380803917984380401977527717120108975163752071599487236034688 (-1047271431290350317/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_7 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3641061024915378104557331092557591422711295320669728096762680654409396631565821008023126882411701500343440139883734842453425723377783407257803662914814689106712858168483752799153594101131049807098491874347326927461033635941720934579075163283947782 (-524206825041427871/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_8 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3641927371899955935715083533224636192368746125946207439628425244847488740620313454458476716299756381253722948892030335285842572307653489748311379351575671776038091269668092561442428098557673738040643515090512326389645380782051355267773783875944708 (-20973262086983169/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0101_9 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3635769825228230522359047686880862576199275744021043567140951959705750826082634854992062441141374213120005720399465934883746242059873756452315632899025474687571150213492322670010631549758455282396111211685223312857833217674857927435545299902599298 (-261722519340856881/62500000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0101 : ChartTree 57 8 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0101_0)
          (.leaf leaf_relativeHlawka330Band0Box0101_1))
        (.leaf leaf_relativeHlawka330Band0Box0101_2))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0101_3)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0101_4)
            (.leaf leaf_relativeHlawka330Band0Box0101_5)))
        (.leaf leaf_relativeHlawka330Band0Box0101_6)))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0101_7)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0101_8)
        (.leaf leaf_relativeHlawka330Band0Box0101_9)))

private theorem support_relativeHlawka330Band0Box0101 : ∀ j, ((model_relativeHlawka330Band0Box0101.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0101_0_valid : leaf_relativeHlawka330Band0Box0101_0.Valid model_relativeHlawka330Band0Box0101 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0101_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_1_valid : leaf_relativeHlawka330Band0Box0101_1.Valid model_relativeHlawka330Band0Box0101 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0101_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_2_valid : leaf_relativeHlawka330Band0Box0101_2.Valid model_relativeHlawka330Band0Box0101 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0101_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_3_valid : leaf_relativeHlawka330Band0Box0101_3.Valid model_relativeHlawka330Band0Box0101 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0101_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_4_valid : leaf_relativeHlawka330Band0Box0101_4.Valid model_relativeHlawka330Band0Box0101 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0101_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_5_valid : leaf_relativeHlawka330Band0Box0101_5.Valid model_relativeHlawka330Band0Box0101 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0101_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_6_valid : leaf_relativeHlawka330Band0Box0101_6.Valid model_relativeHlawka330Band0Box0101 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0101_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_7_valid : leaf_relativeHlawka330Band0Box0101_7.Valid model_relativeHlawka330Band0Box0101 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0101_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_8_valid : leaf_relativeHlawka330Band0Box0101_8.Valid model_relativeHlawka330Band0Box0101 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0101_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0101_9_valid : leaf_relativeHlawka330Band0Box0101_9.Valid model_relativeHlawka330Band0Box0101 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0101) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0101_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0101 : tree_relativeHlawka330Band0Box0101.Valid model_relativeHlawka330Band0Box0101 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0101_0_valid,leaf_relativeHlawka330Band0Box0101_1_valid⟩,leaf_relativeHlawka330Band0Box0101_2_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0101_3_valid,⟨leaf_relativeHlawka330Band0Box0101_4_valid,leaf_relativeHlawka330Band0Box0101_5_valid⟩⟩,leaf_relativeHlawka330Band0Box0101_6_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0101_7_valid,⟨leaf_relativeHlawka330Band0Box0101_8_valid,leaf_relativeHlawka330Band0Box0101_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0101 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0101.orders model_relativeHlawka330Band0Box0101.signs := by
    simpa only [model_relativeHlawka330Band0Box0101,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0101.orders model_relativeHlawka330Band0Box0101.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0101.orders model_relativeHlawka330Band0Box0101.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0101.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0100_3_valid
    · exact cap_relativeHlawka330Band0Box0100_0_valid
    · exact cap_relativeHlawka330Band0Box0100_2_valid
    · exact cap_relativeHlawka330Band0Box0100_6_valid
    · exact cap_relativeHlawka330Band0Box0101_4_valid
    · exact cap_relativeHlawka330Band0Box0100_5_valid
    · exact cap_relativeHlawka330Band0Box0100_7_valid
    · exact cap_relativeHlawka330Band0Box0100_4_valid
  have hExtra : model_relativeHlawka330Band0Box0101.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0101.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0101,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0101.signs i (model_relativeHlawka330Band0Box0101.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0101 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0101,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0101 valid_relativeHlawka330Band0Box0101
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0100 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0101 p ha hb X h he ht

#print axioms solution
