-- Prove2me | solution 1 for Hlawka330.b2r47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:03:52.769492+00:00
-- url     : https://prove2.me/submissions/a1ff5e55-3496-4ffe-94f7-8599d106120e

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

def gridExponentsRelative55d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221056666353, 10221056666356), (10443513018559, 10443513018562), (10667356509787, 10667356509790),
  (10892574891864, 10892574891867), (11119156203862, 11119156203865), (11347088761280, 11347088761283), (11576361145790, 11576361145793),
  (11806962195497, 11806962195500), (12038880995684, 12038880995687), (12272106870025, 12272106870028), (12506629372212, 12506629372215),
  (12742438277988, 12742438277991), (12979523577568, 12979523577571), (13217875468395, 13217875468398), (13457484348247, 13457484348250),
  (13698340808650, 13698340808653), (13940435628591, 13940435628594), (14183759768503, 14183759768506), (14428304364528, 14428304364531),
  (14674060723013, 14674060723016), (14921020315252, 14921020315255), (15169174772450, 15169174772453), (15418515880891, 15418515880894),
  (15669035577314, 15669035577317), (15920725944474, 15920725944477), (16173579206879, 16173579206882), (16427587726708, 16427587726711),
  (16682743999880, 16682743999883), (16939040652279, 16939040652282), (17196470436130, 17196470436133), (17455026226510, 17455026226513),
  (17714701017989, 17714701017992), (17975487921401, 17975487921404), (18237380160732, 18237380160735), (18500371070127, 18500371070130),
  (18764454090997, 18764454091000), (19029622769237, 19029622769240), (19295870752545, 19295870752548), (19563191787826, 19563191787829),
  (19831579718697, 19831579718700), (20101028483069, 20101028483072), (20371532110823, 20371532110826), (20643084721554, 20643084721557),
  (20915680522395, 20915680522398), (21189313805918, 21189313805921), (21463978948095, 21463978948098), (21739670406334, 21739670406337),
  (22016382717574, 22016382717577), (22294110496445, 22294110496448), (22572848433478, 22572848433481), (22852591293385, 22852591293388),
  (23133333913382, 23133333913385), (23415071201566, 23415071201569), (23697798135345, 23697798135348), (23981509759915, 23981509759918),
  (24266201186780, 24266201186783), (24551867592318, 24551867592321), (24838504216393, 24838504216396), (25126106361005, 25126106361008),
  (25414669388976, 25414669388979), (25704188722678, 25704188722681), (25994659842802, 25994659842805), (26286078287153, 26286078287156),
  (26578439649484, 26578439649487)
]

def supportGridRelative55d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative55d16n64[i.val]!⟩

theorem supportGridValidRelative55d16n64 : supportGridRelative55d16n64.Valid (55/39:ℚ) (55/39:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0470_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_0_valid : cap_relativeHlawka330Band2Box0470_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_1_valid : cap_relativeHlawka330Band2Box0470_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_2_valid : cap_relativeHlawka330Band2Box0470_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_2) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_3_valid : cap_relativeHlawka330Band2Box0470_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_4_valid : cap_relativeHlawka330Band2Box0470_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_5_valid : cap_relativeHlawka330Band2Box0470_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_5) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_6_valid : cap_relativeHlawka330Band2Box0470_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_6) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_7_valid : cap_relativeHlawka330Band2Box0470_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0470_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0470_8_valid : cap_relativeHlawka330Band2Box0470_8.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0470_8) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0470 : ChartReplay 64 83 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 3455648157300017731407823274918884875634341907860569596282464709236780812898477918294754582235934176829427911074954767865269778046770832670198726554457485678323912222607766980644513290843141595066097294858576835726055522323362746026727235258088756528449749075439017714284481912603607550276020153974320431347690552979966110267650685182625273463183542276657210827066042471338261632302716154931599946567893690758825820826630607187924159405145501098757958486232985089242338604910789400438464355771271452855139899001016101912479844863578440586899292664080502844936543651275072241361232778923316028851094123994161509340029933752436130097889491492147915963685201456819228405287125155186621152656050336197614660186569969547105001754130136567521671009278855278825429081293488769346232858143135592786672544578836680865304416758129055222376856528002660610610076666022191144017923849601518584221058402120446100570831171888199868917661268694884855511827577435511168365781211129506967109767711564608551896252055654485942218023589141576104807331118832477177701001114083554346094902971043475449333665086743662468045472162764957698422045366950238810616616498511921177660116599008034943181076097683888175670041452576027116502873766040975771018392834692472472703763190192348863502571250485753384201527542978909799684937385082396989123469116747314495799504475334672001190428581318976238675073468520913651537228069442681230750653602965408934458673325977533663116491786742354527739722962254767030197405770527761458700208773014787404137808554509255661236033652325992846586472088990896488470560848663159444397513244654882869058874559716751617773729589064094805205368711561331333388608808920407349171087312150852125641462977853511646208340574821678709308224860073821944922412905251139920840783179553110049649397628547030732077034168052014122088709495571171183096591326738717402504654931540797518227205236480203604720201540729362298445888622855165657171004328047515703197375205048163133190585521136349988731569265040991074522037374524058348265834876373223400875792958530528341089412157904639735358088861854982703151289177349978620145107946835709034071913033816890760783050209 j.val
  caps := ![cap_relativeHlawka330Band2Box0470_0,cap_relativeHlawka330Band2Box0470_1,cap_relativeHlawka330Band2Box0470_2,cap_relativeHlawka330Band2Box0470_3,cap_relativeHlawka330Band2Box0470_4,cap_relativeHlawka330Band2Box0470_5,cap_relativeHlawka330Band2Box0470_6,cap_relativeHlawka330Band2Box0470_7,cap_relativeHlawka330Band2Box0470_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0470_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879946366684486040552960119232150504999010309933062479230099955172105964849676522386412226591709668913189350522700880325031278237110961479947956857461812626543552167962838316259116045950705574042675347203259260271776428540294450969490516693454977 (-104078236390528149329319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879810714265866801684898942929698202899713003343287123441220023747667758818081041711857668053060577247201523645790078317703581896912148470779527042034523383722451678610931350232132911171045737842716864624201623949798174569688713059283028716318849 (-52037298571546144075023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879719107208208436639457354471111331387837714145835877025679485871827892717587554069854027968501329649162097647891725270711430284678962934020773198525963508201613403482147932668765716302110230740316069923512717232743551461943678174876875875139713 (-104072139277264417410069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879813292912073633596647108308932331069938001213098196337573430118139631201146480431036905576089085543240416529691434331128437358595086617998746787609771383209451810767343997545444517529235187533880956747335449380224763917636373393088136271020161 (-104074667799754156077171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879637554266063233544437693196810892787293721874112964987271944887920009766959855242697303624632649918733388010033844448586994152578253073630313066761679820407558727647171048259117259901179621115082190600319792822017298437884777021444077638004865 (-52034975533059751100523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879934827893885198830911054808816239552243209767129992694506492305012337558736342878835802127931472001403820309182009794951248150621540942866998587245329724062653567621824626461373943078117243409088052106278535343887886639916862557914922026307715 (-104077924982651742195171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3878352346577987785464668890986461874638246311525118860575330965295719884366896530305077407591668972183476510463011682062550071517471104583796100598300432714772528271636166808994945025450176833821133118568277983029603406380775737734838389184753795 (-104035477014614259321069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3880457485618924589644236979211656054859395375957618138480173377165156888437365930977671701474483233821346099801324237999098420853945071486164081992689375327253642095437224377199860767480172285413752206802763704737782025434880424568299168152006918 (-20818389285676724816943/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879313634627440955870046510982856967351204104401483995538945017066464297218718172926984173769870764960016692546376315275096589594338482128090202335584432914405414654125136447432731824601383294263367314285411373071053446911062012219681656964493574 (-52030631131376172313869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3880121089500172668180941604135416701799506900677932216144890249888479833111758393723854821819814389935881650687679117204591406407450767063154072349703853755774475216880854405714255290230433233384701206199443670770292164970969885867739985874210947 (-52041461323522443553023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879286545818807303044698215641910389608507102305886708388643009339172509896375945673472320578924935660587760610443609107915516583777630935432471443938003088070814188289590595182624190782316960249381928665013283047172999950972439170556448105672966 (-650378344978236899499/145562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879354033418008703338270078016510642028162727800624870702968046811184549858099376645014525124237944043108967042083352393820807571259647831975742227067694874964919745296482813298683542700835550928795753813250093403744794191806033758008575558004998 (-52031173725088431706869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0470_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3879570848074802866411787150962838025138835507099431754922859011208703657597435415895979030803885339844953109775121513936872618406415566693946727860019731571153439655712624693009989943242873938727500941354075968948269876307708460006817912896205064 (-52034080675985301811023/11645000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0470 : ChartTree 83 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0470_0)
            (.leaf leaf_relativeHlawka330Band2Box0470_1))
          (.leaf leaf_relativeHlawka330Band2Box0470_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0470_3)
          (.leaf leaf_relativeHlawka330Band2Box0470_4)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0470_5)
            (.leaf leaf_relativeHlawka330Band2Box0470_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0470_7)
            (.leaf leaf_relativeHlawka330Band2Box0470_8)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0470_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0470_10)
            (.leaf leaf_relativeHlawka330Band2Box0470_11)))))
    (.leaf leaf_relativeHlawka330Band2Box0470_12)

private def supportIndex_relativeHlawka330Band2Box0470 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0470_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0470.support (supportIndex_relativeHlawka330Band2Box0470 0 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0470_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band2Box0470.support (supportIndex_relativeHlawka330Band2Box0470 64 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0470 : ∀ j, ((model_relativeHlawka330Band2Box0470.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0470 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0470_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0470 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0470_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0470_0_valid : leaf_relativeHlawka330Band2Box0470_0.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0470_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_1_valid : leaf_relativeHlawka330Band2Box0470_1.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0470_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_2_valid : leaf_relativeHlawka330Band2Box0470_2.Valid model_relativeHlawka330Band2Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0470_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_3_valid : leaf_relativeHlawka330Band2Box0470_3.Valid model_relativeHlawka330Band2Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0470_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_4_valid : leaf_relativeHlawka330Band2Box0470_4.Valid model_relativeHlawka330Band2Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0470_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_5_valid : leaf_relativeHlawka330Band2Box0470_5.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0470_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_6_valid : leaf_relativeHlawka330Band2Box0470_6.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0470_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_7_valid : leaf_relativeHlawka330Band2Box0470_7.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0470_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_8_valid : leaf_relativeHlawka330Band2Box0470_8.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0470_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_9_valid : leaf_relativeHlawka330Band2Box0470_9.Valid model_relativeHlawka330Band2Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0470_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_10_valid : leaf_relativeHlawka330Band2Box0470_10.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0470_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_11_valid : leaf_relativeHlawka330Band2Box0470_11.Valid model_relativeHlawka330Band2Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0470_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0470_12_valid : leaf_relativeHlawka330Band2Box0470_12.Valid model_relativeHlawka330Band2Box0470 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0470) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0470_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0470 : tree_relativeHlawka330Band2Box0470.Valid model_relativeHlawka330Band2Box0470 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0470_0_valid,leaf_relativeHlawka330Band2Box0470_1_valid⟩,leaf_relativeHlawka330Band2Box0470_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0470_3_valid,leaf_relativeHlawka330Band2Box0470_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0470_5_valid,leaf_relativeHlawka330Band2Box0470_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0470_7_valid,leaf_relativeHlawka330Band2Box0470_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0470_9_valid,⟨leaf_relativeHlawka330Band2Box0470_10_valid,leaf_relativeHlawka330Band2Box0470_11_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0470_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0470 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0470.orders model_relativeHlawka330Band2Box0470.signs := by
    simpa only [model_relativeHlawka330Band2Box0470,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0470.orders model_relativeHlawka330Band2Box0470.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0470.orders model_relativeHlawka330Band2Box0470.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0470.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0470_0_valid
    · exact cap_relativeHlawka330Band2Box0470_1_valid
    · exact cap_relativeHlawka330Band2Box0470_2_valid
    · exact cap_relativeHlawka330Band2Box0470_3_valid
    · exact cap_relativeHlawka330Band2Box0470_4_valid
    · exact cap_relativeHlawka330Band2Box0470_5_valid
    · exact cap_relativeHlawka330Band2Box0470_6_valid
    · exact cap_relativeHlawka330Band2Box0470_7_valid
    · exact cap_relativeHlawka330Band2Box0470_8_valid
  have hExtra : model_relativeHlawka330Band2Box0470.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0470.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0470,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0470.signs i (model_relativeHlawka330Band2Box0470.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0470 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0470,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0470 valid_relativeHlawka330Band2Box0470
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(55/16 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0470 p ha hb X h he ht

#print axioms solution
