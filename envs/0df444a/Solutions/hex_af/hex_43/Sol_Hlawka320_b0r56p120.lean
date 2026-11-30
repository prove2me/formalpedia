-- Prove2me | solution 1 for Hlawka320.b0r56p120
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:25:15.323557+00:00
-- url     : https://prove2.me/submissions/40d3bd00-190c-4e8b-8331-15613b0b47f8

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

def gridExponentsRelative519d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226672143651, 10226672143654), (10454903888085, 10454903888088), (10684682089258, 10684682089261),
  (10915993909111, 10915993909114), (11148826804026, 11148826804029), (11383168513898, 11383168513901), (11619007051749, 11619007051752),
  (11856330693871, 11856330693874), (12095127970457, 12095127970460), (12335387656687, 12335387656690), (12577098764246, 12577098764249),
  (12820250533243, 12820250533246), (13064832424510, 13064832424513), (13310834112261, 13310834112264), (13558245477078, 13558245477081),
  (13807056599224, 13807056599227), (14057257752245, 14057257752248), (14308839396860, 14308839396863), (14561792175112, 14561792175115),
  (14816106904774, 14816106904777), (15071774573989, 15071774573992), (15328786336138, 15328786336141), (15587133504916, 15587133504919),
  (15846807549615, 15846807549618), (16107800090596, 16107800090599), (16370102894941, 16370102894944), (16633707872278, 16633707872281),
  (16898607070769, 16898607070772), (17164792673256, 17164792673259), (17432256993553, 17432256993556), (17700992472873, 17700992472876),
  (17970991676403, 17970991676406), (18242247289990, 18242247289993), (18514752116957, 18514752116960), (18788499075039, 18788499075042),
  (19063481193419, 19063481193422), (19339691609876, 19339691609879), (19617123568033, 19617123568036), (19895770414700, 19895770414703),
  (20175625597309, 20175625597312), (20456682661439, 20456682661442), (20738935248421, 20738935248424), (21022377093025, 21022377093028),
  (21307002021227, 21307002021230), (21592803948047, 21592803948050), (21879776875457, 21879776875460), (22167914890356, 22167914890359),
  (22457212162616, 22457212162619), (22747662943181, 22747662943184), (23039261562234, 23039261562237), (23332002427418, 23332002427421),
  (23625880022108, 23625880022111), (23920888903746, 23920888903749), (24217023702216, 24217023702219), (24514279118276, 24514279118279),
  (24812649922031, 24812649922034), (25112130951457, 25112130951460), (25412717110963, 25412717110966), (25714403369999, 25714403370002),
  (26017184761702, 26017184761705), (26321056381581, 26321056381584), (26626013386243, 26626013386246), (26932050992150, 26932050992153),
  (27239164474411, 27239164474414)
]

def supportGridRelative519d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative519d160n64[i.val]!⟩

theorem supportGridValidRelative519d160n64 : supportGridRelative519d160n64.Valid (519/359:ℚ) (519/359:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (259/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (298432403433/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1652742914329/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1548432403433/1250000000000 : ℝ) ^ (259/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1548432403433/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(259/80:ℚ)) ⟨1548432403433, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14040202141793/10000000000000 : ℝ) ^ (259/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14040202141793/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(259/80:ℚ)) ⟨14040202141793, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (259/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15229859/12950000:ℚ),(36908901/16187500:ℚ),(709413/1000000:ℚ),(298432403433/1250000000000:ℚ),(1652742914329/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap561200_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(294407/100000000:ℚ),(294407/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_0_valid : cap_relativeHlawka320Band0BoxCap561200_0.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_0) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972770914067/10000000000000:ℚ),(73541/25000000:ℚ),(1236367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_1_valid : cap_relativeHlawka320Band0BoxCap561200_1.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_1) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9972770914067/10000000000000:ℚ),(1236367/50000000:ℚ),(73541/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_2_valid : cap_relativeHlawka320Band0BoxCap561200_2.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_2) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(294407/100000000:ℚ),(138357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_3_valid : cap_relativeHlawka320Band0BoxCap561200_3.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_3) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(138357/10000000:ℚ),(294407/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_4_valid : cap_relativeHlawka320Band0BoxCap561200_4.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_4) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493192728083/2500000000000:ℚ),(691219/50000000:ℚ),(1236367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_5_valid : cap_relativeHlawka320Band0BoxCap561200_5.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_5) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493192728083/2500000000000:ℚ),(1236367/50000000:ℚ),(691219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_6_valid : cap_relativeHlawka320Band0BoxCap561200_6.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_6) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561200_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9945589339067/10000000000000:ℚ),(308839/12500000:ℚ),(308839/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561200_7_valid : cap_relativeHlawka320Band0BoxCap561200_7.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561200_7) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561200 : ChartReplay 64 109 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative519d160n64 (by decide) (519/359:ℚ) 40719943078565184957109483376564876452349663095521572118859106313833209202339444763466660314056463052381151367837759790314609390647106087912303870388542123964393088667747777185349278477169707520627442326609774539598820340041935845609098969487079118866785321496817406260401893320637722171245778731605316616034085957567204828051203781637358174302213905963738583405159256825276262183078482510431572530808558218698705703935925105008746814000821318501656389874987400839436236727457470209771272925173646033601089494761339803847956305788508971808325589282256653472766645762138399321486631439849552879619221338533676190829819323013961525843442104860563986384804622994442073628830439227455816302134093998184428255117582809744489067573838039340350843994685017617508473278638222454072058764175485058140867093011875619926842811017230158082617312142554247515022367198904300661050969008815288041965426218847268000618616114229171569569607508333076712869768468724332626817840957767228715646686106270480304131852046758442836228620184931967541232668292962278843844692857795142374685325615327073258858742610891784646632617138631160976263751528943066739856156556893493708173765037781722268502590862888681620413514728022549139724292193708387706356524305951881109100579966519306178639920579180998983518574981325888431109915766736371637669411857474378424320093888903391929118927913446188493243081701868269479312676908002574147071891845307715730741777334169020413772004148543162542582645521049291205876242206218316949694757033645448954889215094005452044972522746588163515046621264759918033558849374079581553482420509887413554846986534198564802824607429594668545793739565169361572302334979110457435164345839080986095140121906435818623281614392858528946711816168425655519026078060765241439473874750239771320095915974319530135777918851403498439965433686623100305192898274506471747350927606760887592454015906384690949752615128302814101667264355104750909675924251873157484352858114287222941814109217956958018145971574066323799364827437940638549369661525370444934801694845975622736270211625889883952364811653227894984001471254753768063010925280985925868799541646000655129244478367166930761801132600743665481431260409081531264390790423690032212777854119109838488547491272264216203061529928328430044928148646722831542816032564717987049250455200177611700100089527022374828829945544756256558225737954020475163804069701062373162396026482002060653971056689744030101689677369327283203929250252413368474703162122479905645415153281823696555382947246140639612361138991636625922458990185048675709919481566479047179401202494500918393042569830649463518462767012469778455144171016054649222330272900383534659987088746923241059186500247859039805429946273170945847444092599896908555870495137464765181488101635264470365475449102449102045792189420361884619734849941977523 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561200_0,cap_relativeHlawka320Band0BoxCap561200_1,cap_relativeHlawka320Band0BoxCap561200_2,cap_relativeHlawka320Band0BoxCap561200_3,cap_relativeHlawka320Band0BoxCap561200_4,cap_relativeHlawka320Band0BoxCap561200_5,cap_relativeHlawka320Band0BoxCap561200_6,cap_relativeHlawka320Band0BoxCap561200_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561200_0 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3520559611387618854161375917933448911769525356366055884386116128095370413987623959282318508970476354682949040194382241333114459850249246284235044343031346956353738041781688081569064911918257148000748752595259246931524515250006013121934046343860480 (-10502100259104426099/2590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_1 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519599677778597707220385298904551026834181802946803426351964342353048247944395654608916133290901121648480058496572377699350822679493097476854386425523059590409114276351830345470570105680533116737429632231287255564729798734636209922561141388480768 (-131240461858274152956101/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_2 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521105633210105341061613641978567821457346131767168997191084235432733604779371387801056385374283677530410250012096423733088433002926862345655435303410277780334781556187604280702695087603911993325866416527372589234212145558667588891155736140939392 (-525186460031796980620251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_3 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519682038175616340843270805643315849715290536694097459145937763867900106133643170156376730821284194630607309250948809128448372496298403186952040299131577117092366299242796833844466450988501752789550652208824967214068484692079296265550904779739396 (-10499482520127867771/2590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_4 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3510350021742143933872980137987063756987603328432188121400321713382991681586340675259986205363843310656129317904830762328952031818011896703631943506231510741868009888632306013406955539822645462953025401865843521459589698302504155177517694152683650 (-130895555066325099190173/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_5 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3520447739817348748815082946549192219896238239709565043313731655291010172635714721364642112111243790818172382942342479277424249756659201904772487725059659052363596000289387141011341474076718834542436174980855013924630043529215921006792537218617600 (-525088344604629354427101/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_6 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519256144800647353060031727243976760701459442558455083017271882483350793578694310428718287365629566288232629684497434437281351487084534763422563254940607394235432014755778525386832435381180679201152499835907099590732340533438205698836851264209024 (-524910612177777018743199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_7 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3508691301058102786490796144684182871278955345223572815989070778809146704085544245783617599840524215166868702032431573771821978283858761456571432038176520014218494651290077009935606657930073746485717079915805936841123746523835707989670608964710530 (-26166740837877522732627/6475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_8 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521477244780081296398386960322462335313124263928753685716572426676517036581885823236515712614671306512365165776577916374174397200227430688420996845276141256803282390669285195669036416116902168873480160513420106701001280830331620193169375012720896 (-525241890957764977304153/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_9 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519755073771201465479354522195170128648218506639064720639003134389424499771372442158990428620345357742677229939273984326737134154333282189922359675475439237077996454636704946466670431769934662099033072010426363880258009873339666986321269720735872 (-131246255193776253256101/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_10 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3520887542253673315653868892762184464649264804154963663030436828487515157258948623680972178105825347015186932202726832891382774685558949395668944044975011646219781167638276663936490401760951267165900993157053614401783543983609692305596543908319492 (-525153938438100437393199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_11 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521781733407894698620839305603636260325399277659744190042209580160886939495293103158769251696943542947315013864574005038276947138726005575566309529485318155363818797431281675766566606218276768690899561401622240483631897783682554248067461524885764 (-10505746041619385859/2590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_12 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519767654439057059517684078742712165135536015902053183490010273663803053640786715991889543377406326010191398818618046920035807525836321788442320999563614048291715092044157620874169937067330476306664051951627570086058263079116679698711948831887620 (-10499737900712977448769/2590000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_13 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521215811729835505942004248680487249153612558346825133378812250628311627411190456393877209895268793206685963438647718730415366319877628425184230585321430831601853324748420972593303919158492264528549261255884429090900234046340810991404975251890306 (-65650362650547817132269/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_14 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521801268606428595466778457498123488535863973927113483012601970551460870118518236970499467065589087790740178332903395677082120355944017314898796356824662451803661110045077911887133812892327479479455245011355686112413700073811787515655928589193472 (-525290220092225653520251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_15 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519833995973278081020495419314071885998232195631061723505983522377436885987418275196648406138392060502529373015352228525444997103327426450073969579461588622631573712410354902659854614031495530404173252939383836752859111446186674037916330979098752 (-524996787491599747435047/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_16 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3520443598355259413039919376470191588263975694636580058557745423339851702727602818367004071420877864359822126922193805157774023466878925567699441840592953354111720796258391118045697456520719090864489514126045763435985898412845400083158296077144320 (-105017542834685334626091/25900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_17 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3519552480738940148490257068414016089107479593832623272793183243985663324349514917017013708059478923707223165300394192392832821797122043130489234641737836299323641456382286190907594543315684950941870789313075499971627800386834109638683113915146368 (-104990961483316905453909/25900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561200_18 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3521666944581309992703514138542402685970214859476724646254615857051230022540897793921446472303820690892482378377781975800483173508401117098315774673264876842651387967081214466923401882355658422715592571823531434498387121793909334293435411610513538 (-65658773686966902778699/16187500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561200 : ChartTree 109 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561200_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap561200_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_2))
          (.leaf leaf_relativeHlawka320Band0BoxCap561200_3))
        (.leaf leaf_relativeHlawka320Band0BoxCap561200_4))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561200_5)
          (.leaf leaf_relativeHlawka320Band0BoxCap561200_6))
        (.leaf leaf_relativeHlawka320Band0BoxCap561200_7)))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561200_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap561200_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap561200_13))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_15))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_16)
            (.leaf leaf_relativeHlawka320Band0BoxCap561200_17)))
        (.leaf leaf_relativeHlawka320Band0BoxCap561200_18)))

private def supportIndex_relativeHlawka320Band0BoxCap561200 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561200_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561200.support (supportIndex_relativeHlawka320Band0BoxCap561200 0 (by decide) j)).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561200_through109 : ∀ j : Fin 45, ((model_relativeHlawka320Band0BoxCap561200.support (supportIndex_relativeHlawka320Band0BoxCap561200 64 (by decide) j)).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561200 : ∀ j, ((model_relativeHlawka320Band0BoxCap561200.support j).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561200 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561200_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561200 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561200_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561200_0_valid : leaf_relativeHlawka320Band0BoxCap561200_0.Valid model_relativeHlawka320Band0BoxCap561200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561200_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_1_valid : leaf_relativeHlawka320Band0BoxCap561200_1.Valid model_relativeHlawka320Band0BoxCap561200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561200_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_2_valid : leaf_relativeHlawka320Band0BoxCap561200_2.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561200_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_3_valid : leaf_relativeHlawka320Band0BoxCap561200_3.Valid model_relativeHlawka320Band0BoxCap561200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561200_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_4_valid : leaf_relativeHlawka320Band0BoxCap561200_4.Valid model_relativeHlawka320Band0BoxCap561200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561200_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_5_valid : leaf_relativeHlawka320Band0BoxCap561200_5.Valid model_relativeHlawka320Band0BoxCap561200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561200_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_6_valid : leaf_relativeHlawka320Band0BoxCap561200_6.Valid model_relativeHlawka320Band0BoxCap561200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561200_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_7_valid : leaf_relativeHlawka320Band0BoxCap561200_7.Valid model_relativeHlawka320Band0BoxCap561200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561200_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_8_valid : leaf_relativeHlawka320Band0BoxCap561200_8.Valid model_relativeHlawka320Band0BoxCap561200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561200_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_9_valid : leaf_relativeHlawka320Band0BoxCap561200_9.Valid model_relativeHlawka320Band0BoxCap561200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561200_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_10_valid : leaf_relativeHlawka320Band0BoxCap561200_10.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561200_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_11_valid : leaf_relativeHlawka320Band0BoxCap561200_11.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561200_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_12_valid : leaf_relativeHlawka320Band0BoxCap561200_12.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561200_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_13_valid : leaf_relativeHlawka320Band0BoxCap561200_13.Valid model_relativeHlawka320Band0BoxCap561200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561200_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_14_valid : leaf_relativeHlawka320Band0BoxCap561200_14.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561200_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_15_valid : leaf_relativeHlawka320Band0BoxCap561200_15.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561200_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_16_valid : leaf_relativeHlawka320Band0BoxCap561200_16.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561200_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_17_valid : leaf_relativeHlawka320Band0BoxCap561200_17.Valid model_relativeHlawka320Band0BoxCap561200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561200_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561200_18_valid : leaf_relativeHlawka320Band0BoxCap561200_18.Valid model_relativeHlawka320Band0BoxCap561200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561200_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561200 : tree_relativeHlawka320Band0BoxCap561200.Valid model_relativeHlawka320Band0BoxCap561200 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561200_0_valid,leaf_relativeHlawka320Band0BoxCap561200_1_valid⟩,leaf_relativeHlawka320Band0BoxCap561200_2_valid⟩,leaf_relativeHlawka320Band0BoxCap561200_3_valid⟩,leaf_relativeHlawka320Band0BoxCap561200_4_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561200_5_valid,leaf_relativeHlawka320Band0BoxCap561200_6_valid⟩,leaf_relativeHlawka320Band0BoxCap561200_7_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561200_8_valid,leaf_relativeHlawka320Band0BoxCap561200_9_valid⟩,leaf_relativeHlawka320Band0BoxCap561200_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561200_11_valid,leaf_relativeHlawka320Band0BoxCap561200_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561200_13_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561200_14_valid,leaf_relativeHlawka320Band0BoxCap561200_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561200_16_valid,leaf_relativeHlawka320Band0BoxCap561200_17_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561200_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561200 (p : ℝ) (hpa : (259/80 : ℝ)≤p) (hpb : p≤(519/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561200.orders model_relativeHlawka320Band0BoxCap561200.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561200,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561200.orders model_relativeHlawka320Band0BoxCap561200.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561200.orders model_relativeHlawka320Band0BoxCap561200.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561200.caps j).Valid (259/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561200_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561200.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561200.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561200,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561200.signs i (model_relativeHlawka320Band0BoxCap561200.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561200 p (259/80 : ℝ) (519/160:ℚ) (519/359:ℚ) supportGridRelative519d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative519d160n64,support_relativeHlawka320Band0BoxCap561200,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561200 valid_relativeHlawka320Band0BoxCap561200
private def cap_relativeHlawka320Band0BoxCap561201_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(138357/10000000:ℚ),(138357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561201_6_valid : cap_relativeHlawka320Band0BoxCap561201_6.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561201_6) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561201 : ChartReplay 64 150 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative519d160n64 (by decide) (519/359:ℚ) 10874664168580872101686357330425631122566383350877171088354326169730105888909724219138152014786096950455072838460548212823778010752189547503726162389940241794800727214415959629083488027779479151943350859130845595257279489326414410238928291294071970490280060851238473020556491080642621734237324245723776882577990510051851374879479032772917149430033325480253306209932602264871344363233379748864025619037201933147499550448303129927101696859696408624692085485651014427307891977205386484690845647976288413852373860281772533607930389752856501897483100878476899328452395950176578931123327223353627613252936656798978207553696296448402498382548799232488373918448118919825781079784216550994818189935132260871516132554405329886131684024006563827754147198336012912725529582012263217903479744318147983392067430514719084085085954831310888618808166926262264150231556406799093229710983670012658601437153704628285934125062274134636940346872698151658379263772613417670366898623411182039788879422373119167078099542659253551618937097035416036068227076873572706284442527403133791309371544911298073679875703669636356948547916145796928132597509587210562418005704580329996443059993883251913765170947970607153409497886160060736956409513500497479551749584182305715464469306560649143684944329829471049182774536566068977145119509530515500677067541525259082580158882047059621732557609351145612068677315670744706823733635382843689183947717797832358203264289064130440704213865709865058627979557757482237876599182851025739121372540082631335531737086901252871834894122656701609932277124921028872179142672153668865906343441676085184202702122205796010275946178438984907320211351858891910042978838852456386084328968614308828188927892644901539587475424448970587176384241365150324357640931874008260001430003955357882029562822912691144911863254234683661502339730472948745368685534410396007077672969151361686117134027366517642463054615198454547569856736618419382375250991225603729284623097133580724468614803289867685673196494238730473230636270433174860456477060340990723914460177497630159477593442450137387752343949456379962732848816455752132530574715287319845584495122535386455262671300159688652488354520687773666877034127142308572875187355994248904006850990848874603409872854741642338811242221224368594966699102641241601806487093881252951084540343005364954298871426185396089377056333885532899219453420581761741638111427326778610537027170971273507637229854109188591870512166873076147060295808997668546678500495126341016826779680776189238136984982413941449801587647731767531008128291765544858606281230893347020684215818465279514449919543335964204286564042439577192612241187291422455136211660751552036815495495495391880572093727773094177021377785296251410496554604801048857287625752718595397456877349077679663755270823318939083239939530921178384557004531794121819002599178514084121913129635761364340018611618750965885546456580547099427742676473430404631005651347716681672007193756096317842706890115744148812899256803114809354479440473727488869547805901246522177126795575293181496671589407769446838751790571571810697786084265430998207394334972273959517893870801616974711323639440485481980681253725477966864129879584203487883016780189954442196977715553786642529449162837737865203112161619235139997253974630037466033516550084904667740904146671676053504319948043788129752602168938511359929504756685356705732788594500119344273677272546677717018126127721891258636275015714629274974163223519957326826546120051180446988085977465536537287360762320454935124512995678314172508585322715868026564912088556810861334997831890996870033712741739679067633103726665632279260301199356345700902576733731438907789479474652897053686752693267218216929766850075108188214740843665117446149479838573614450845054717772979790551831483945874920155498438348614553885448694321226170157599385837133755507762026426547546177094019240411361471678655830157921825 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561200_0,cap_relativeHlawka320Band0BoxCap561200_2,cap_relativeHlawka320Band0BoxCap561200_1,cap_relativeHlawka320Band0BoxCap561200_7,cap_relativeHlawka320Band0BoxCap561200_5,cap_relativeHlawka320Band0BoxCap561200_4,cap_relativeHlawka320Band0BoxCap561201_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561201_0 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520894809347528218772061252828516880135787152611108116564432273364390361464646608890225585587167457407237362624657715387230297759259779053988030480715199798743284590017580340561206588452498039852330559093328228367361992535862013265065333983416576 (-262577506755122985220847/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_1 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520771555268245232189551036417326690599925025896147147475670286236624572423647391908455539709505678469332472767284666401868662015955465595305036098902257985980721008886573300817605574281241250363460101869462333975285894671973098855384176969781504 (-131284157648460923968601/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_2 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520402209781298540644292750596171005567063376995409802133038589703778008637682022037601107433955288608222060339831961766114342783915743389524082661781663803965381179084471325298410388621041162132827323330962703713570841288273991538935251800649856 (-525081544353267006628557/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_3 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520360196080985861306561915686441168927153085086784010345268312334368005381701102414030723307826530355135019401833890767730404058112760642109543863506829729562065548382411390538721150622674907922339345865313735354954894657290337468915974190874752 (-525075277068697394970251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_4 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520558178806392923378575599415335746448453388193998840480197715439247666621687154605202036663090398891312476728900350081676103487269731560276536682159100579609401027178725060131903360540720267631685689682216263190595574565794120708363879210422528 (-525104814503961757254153/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_5 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520527834131336741226251909484740933139821148832827177965673163171071437602245996359773233186541151152773138099879622593079530878359614258596339026464358618956704331189407830414364213958806436673435359979781734951851638701167331425967699701666048 (-262550141354867965070251/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_6 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520192662218359096277528871341407722806724651336901465509774470434064079214354787593128870028269164303004245767922765295738648821509570832524378747914997372470424422403835911659316725421454117307294851883299955778649022213115501318722185553608832 (-525050296790175341570251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_7 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520192219420525662668431216874291808932607788378646274707899676778380977923547491264076997886448436745798482417116687874196740187675871428794704397725181330861370020878076207832099999211429907765959476683443982740658867457646969729159077503873152 (-10501004519998699323/2590000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_8 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520876316026249102029320410280400207527240852679717542252456969620653353547953799615686774684788687886573863797363448812561995325186828027889396346974099508836553903455248366295709920265433360799485654974600963058707700435087542704048216464036096 (-131288064977568612968601/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_9 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520404397723534411245852617889012741862786628536417501876108760022231186271792198896112418651888191068535551029320672660369296928475377067731288634745992712655962992465813316764885617865588505176698810134992248370651431473813687289029378039484673 (-525081879845807295495847/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_10 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520582506640300767598014985918331596537016993580314644331559812676259723644217854312010069926485316066261338347842263928103255932755651972005389327633493192497698216356691878800173964971626491062731714144093051976265075512609055400526498178666752 (-525108436481622240520251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_11 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520205268933146683060480157520204569397729810328288365334341959220502409371503497985992303613245615339614653630473054927653387095294272958859522068663096571743263555751727282024843592434159051261255669000552581971390948329956093665422471953518849 (-525052163959905968470251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_12 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520920726044249783934286110883743980079570996221247209495415834068285070384161452380346095833496139104352198477703295471277422506792459193068143217110134164142892619700488357135405906637317144218089912693837372332853778271138744771728253219901696 (-131289720129061968949851/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_13 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520666299618544894878493832126890127331997025696560912159553905620791567745766076138390313719626992567267223638810732939025678287436779839230490389151637114159469574952613469437153862816308138338162245597913356038839015725134625016706820014477569 (-131280232807901361887351/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_14 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520800597596731725074689267371509747647176472753914434965844057715194365827484477276342723551770145661185818643891945875323607564007787440592223886309743773297068088387408943985713191214871866712464324966585314570470135870609745611293016221159680 (-105028194411708533213931/25900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_15 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520929165250016078964674353686027996832444144846794206297982746247457633900039225822433490113284572138888204644794240848343422133078676244832595674589865108575732907811948187016382727527026447689093371221146917942406278460341731222710619558777089 (-525160145860619452335753/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_16 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3521135613228121298045623579674397571704007044051974337171961173990508651428465105396720344027139575784398820445607586272671182651525056638617817892222619393727845263310035784044631635376859920751284843413127335193507842666451013139917130783277186 (-131297733526410863965173/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_17 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3521421712722382680218382709863226361613282688739953775641413148092976627342726220036160450108309727742782784271112589538801272632370979249576531891395044848232716205116346480542266312737585217602635702537818444427827366685619709984720801466552581 (-5252336105265040834689/1295000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_18 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3511834540549126657908859423865532280137881023064392434197702300085683194527391817028460663693444733982064982661949401168794703391518368706044235168950085124648408926869451965120676262929805457593990549097208745809770836054622007259461205624463490 (-130950910454779256493237/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_19 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3519533831136073566837786745723851293474492189792478798374019789693001790624911151416391192236722089100113335040323239901975264746387561947307298910702328982907950093372051171253557954943652164470911890207990954788660856560067349904629714750673157 (-524952020524565264120251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_20 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3520585085286506746378683680034284417476815046171007736321387176748398743990315255172916069474084310716505212660501167607701299768510432360293717160055813182746795329118063356702692913799213664081857056090922964023201948788317526660371324766916869 (-525108814472152148510047/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561201_21 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3517768865018938878955314504707658828396604744647009248473528672718535249188765047064181105312168251589063291846659975361203202996243205551519879285056622264939691438485508505816168158752823008689462281109621463770721688784447176861490807282483330 (-65586096109042860166199/16187500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561201 : ChartTree 150 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_1))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_3)))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_5))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_7))))
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_9))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_11)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap561201_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap561201_16))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap561201_17)
        (.leaf leaf_relativeHlawka320Band0BoxCap561201_18))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap561201_19)
          (.leaf leaf_relativeHlawka320Band0BoxCap561201_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap561201_21)))

private def supportIndex_relativeHlawka320Band0BoxCap561201 {n : ℕ} (start : ℕ) (h : start+n≤150)
    (j : Fin n) : Fin 150 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561201_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561201.support (supportIndex_relativeHlawka320Band0BoxCap561201 0 (by decide) j)).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561201_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561201.support (supportIndex_relativeHlawka320Band0BoxCap561201 64 (by decide) j)).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561201_through150 : ∀ j : Fin 22, ((model_relativeHlawka320Band0BoxCap561201.support (supportIndex_relativeHlawka320Band0BoxCap561201 128 (by decide) j)).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561201 : ∀ j, ((model_relativeHlawka320Band0BoxCap561201.support j).witness).Valid supportGridRelative519d160n64 (519/359:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561201 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561201_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561201 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561201_through128 a
    rwa [hEq] at hValid
  by_cases ht150 : j.val<150
  · let a : Fin 22 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561201 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561201_through150 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561201_0_valid : leaf_relativeHlawka320Band0BoxCap561201_0.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561201_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_1_valid : leaf_relativeHlawka320Band0BoxCap561201_1.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561201_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_2_valid : leaf_relativeHlawka320Band0BoxCap561201_2.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561201_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_3_valid : leaf_relativeHlawka320Band0BoxCap561201_3.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561201_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_4_valid : leaf_relativeHlawka320Band0BoxCap561201_4.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561201_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_5_valid : leaf_relativeHlawka320Band0BoxCap561201_5.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561201_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_6_valid : leaf_relativeHlawka320Band0BoxCap561201_6.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561201_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_7_valid : leaf_relativeHlawka320Band0BoxCap561201_7.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561201_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_8_valid : leaf_relativeHlawka320Band0BoxCap561201_8.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561201_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_9_valid : leaf_relativeHlawka320Band0BoxCap561201_9.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561201_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_10_valid : leaf_relativeHlawka320Band0BoxCap561201_10.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561201_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_11_valid : leaf_relativeHlawka320Band0BoxCap561201_11.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561201_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_12_valid : leaf_relativeHlawka320Band0BoxCap561201_12.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561201_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_13_valid : leaf_relativeHlawka320Band0BoxCap561201_13.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561201_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_14_valid : leaf_relativeHlawka320Band0BoxCap561201_14.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561201_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_15_valid : leaf_relativeHlawka320Band0BoxCap561201_15.Valid model_relativeHlawka320Band0BoxCap561201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561201_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_16_valid : leaf_relativeHlawka320Band0BoxCap561201_16.Valid model_relativeHlawka320Band0BoxCap561201 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561201_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_17_valid : leaf_relativeHlawka320Band0BoxCap561201_17.Valid model_relativeHlawka320Band0BoxCap561201 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561201_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_18_valid : leaf_relativeHlawka320Band0BoxCap561201_18.Valid model_relativeHlawka320Band0BoxCap561201 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561201_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_19_valid : leaf_relativeHlawka320Band0BoxCap561201_19.Valid model_relativeHlawka320Band0BoxCap561201 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561201_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_20_valid : leaf_relativeHlawka320Band0BoxCap561201_20.Valid model_relativeHlawka320Band0BoxCap561201 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561201_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561201_21_valid : leaf_relativeHlawka320Band0BoxCap561201_21.Valid model_relativeHlawka320Band0BoxCap561201 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561201_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561201 : tree_relativeHlawka320Band0BoxCap561201.Valid model_relativeHlawka320Band0BoxCap561201 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561201_0_valid,leaf_relativeHlawka320Band0BoxCap561201_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561201_2_valid,leaf_relativeHlawka320Band0BoxCap561201_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561201_4_valid,leaf_relativeHlawka320Band0BoxCap561201_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561201_6_valid,leaf_relativeHlawka320Band0BoxCap561201_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561201_8_valid,leaf_relativeHlawka320Band0BoxCap561201_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561201_10_valid,leaf_relativeHlawka320Band0BoxCap561201_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561201_12_valid,leaf_relativeHlawka320Band0BoxCap561201_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561201_14_valid,leaf_relativeHlawka320Band0BoxCap561201_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561201_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561201_17_valid,leaf_relativeHlawka320Band0BoxCap561201_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561201_19_valid,leaf_relativeHlawka320Band0BoxCap561201_20_valid⟩,leaf_relativeHlawka320Band0BoxCap561201_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561201 (p : ℝ) (hpa : (259/80 : ℝ)≤p) (hpb : p≤(519/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561201.orders model_relativeHlawka320Band0BoxCap561201.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561201,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561201.orders model_relativeHlawka320Band0BoxCap561201.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561201.orders model_relativeHlawka320Band0BoxCap561201.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561201.caps j).Valid (259/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561200_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561200_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561201_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561201.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561201.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561201,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561201.signs i (model_relativeHlawka320Band0BoxCap561201.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561201 p (259/80 : ℝ) (519/160:ℚ) (519/359:ℚ) supportGridRelative519d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative519d160n64,support_relativeHlawka320Band0BoxCap561201,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561201 valid_relativeHlawka320Band0BoxCap561201
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (259/80 : ℝ)≤p) (hb : p≤(519/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561200 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561201 p ha hb X h he ht

#print axioms solution
