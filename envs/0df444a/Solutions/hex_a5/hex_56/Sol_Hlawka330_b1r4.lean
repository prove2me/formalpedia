-- Prove2me | solution 1 for Hlawka330.b1r4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:26:58.344442+00:00
-- url     : https://prove2.me/submissions/70153632-c96a-4fc1-ac03-121b7fb01821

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

def gridExponentsRelative537d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223298739553, 10223298739556), (10448060274808, 10448060274811), (10674271806388, 10674271806391),
  (10901920836905, 10901920836908), (11130995159481, 11130995159484), (11361482846868, 11361482846871), (11593372241132, 11593372241135),
  (11826651943846, 11826651943849), (12061310806781, 12061310806784), (12297337923054, 12297337923057), (12534722618697, 12534722618700),
  (12773454444640, 12773454444643), (13013523169063, 13013523169066), (13254918770112, 13254918770115), (13497631428940, 13497631428943),
  (13741651523078, 13741651523081), (13986969620089, 13986969620092), (14233576471510, 14233576471513), (14481463007060, 14481463007063),
  (14730620329094, 14730620329097), (14981039707296, 14981039707299), (15232712573596, 15232712573599), (15485630517298, 15485630517301),
  (15739785280410, 15739785280413), (15995168753163, 15995168753166), (16251772969708, 16251772969711), (16509590103994, 16509590103997),
  (16768612465794, 16768612465797), (17028832496900, 17028832496903), (17290242767452, 17290242767455), (17552835972418, 17552835972421),
  (17816604928200, 17816604928203), (18081542569368, 18081542569371), (18347641945516, 18347641945519), (18614896218230, 18614896218233),
  (18883298658174, 18883298658177), (19152842642266, 19152842642269), (19423521650969, 19423521650972), (19695329265668, 19695329265671),
  (19968259166142, 19968259166145), (20242305128120, 20242305128123), (20517461020927, 20517461020930), (20793720805199, 20793720805202),
  (21071078530686, 21071078530689), (21349528334118, 21349528334121), (21629064437150, 21629064437153), (21909681144366, 21909681144369),
  (22191372841352, 22191372841355), (22474133992832, 22474133992835), (22757959140855, 22757959140858), (23042842903052, 23042842903055),
  (23328779970933, 23328779970936), (23615765108249, 23615765108252), (23903793149397, 23903793149400), (24192858997871, 24192858997874),
  (24482957624771, 24482957624774), (24774084067345, 24774084067348), (25066233427578, 25066233427581), (25359400870825, 25359400870828),
  (25653581624480, 25653581624483), (25948770976686, 25948770976689), (26244964275082, 26244964275085), (26542156925581, 26542156925584),
  (26840344391191, 26840344391194)
]

def supportGridRelative537d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative537d160n64[i.val]!⟩

theorem supportGridValidRelative537d160n64 : supportGridRelative537d160n64.Valid (537/377:ℚ) (537/377:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_0_valid : cap_relativeHlawka330Band1Box0040_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_1_valid : cap_relativeHlawka330Band1Box0040_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_2_valid : cap_relativeHlawka330Band1Box0040_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_3_valid : cap_relativeHlawka330Band1Box0040_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_4_valid : cap_relativeHlawka330Band1Box0040_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_4) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_5_valid : cap_relativeHlawka330Band1Box0040_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_6_valid : cap_relativeHlawka330Band1Box0040_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_6) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0040_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0040_7_valid : cap_relativeHlawka330Band1Box0040_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0040_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0040 : ChartReplay 64 87 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n64 (by decide) (537/377:ℚ) 109611582666512296689710142687485338872833877863570820021935398370438880504196692486637223217722934680017142789858517081715906429000495982584712629128356245048724843177121113055468123281271072425859569545169751769736321906133146991420174947562644973277349681811424004605977357050939985445750913104983411649263404253312887418343547945645074886834471369598414807483847562501176541595020663063826192986798019142771350161963083368140959576505288340667943038853072665820600133349328323010042021470554133978258667287467477215490460553874509827671603492856374381630755278067030308603733002035459263995833551016729606264830333206406134998250047234421538179709147813814144672614425996828141097623095599084269285085923465636684474717423014871046646339592902241690474875999316380467895320366585111316496937302881997009845941707228684255693059622633988209767571568167325917799191726635974246773732955334807883882614097602509752109638551449071768060474757053679867643190061209665544624464298372995327388655037477286186463689403474028983815655321371017923870106498579477538777745080555531067556905977538235150406783065461006000839307881879262692301877937752440879802993727609191652123988134864520120265750546174957928529720052668113105819029091856476109718239817377608095611669613153501068951276213148632542396489506087167635788408059625521382349653314325679216612656535455849707710160080394191009381602441439806863186087616657753797812520063992492295314234209431952997749061953313936148896679079644002788748694663306304719030439250061367269744582073473138851305329930077125034971306336250447043751777839806570075168564391633632271362380657692245171290921565443289032010431128799955245990086941867340837183523406324381853771421220034673751666600034853203404134270332083725295932961713048618598872029797348972127111847345618208027438621873827369088956284654748398942405757756427594158641527951897145527358070514184787488748761045393462810831605309867142548362632174694217789542533364867697236598441778707499988626374228439878326957493408518892746029414458335096580200940648044438056514752331380249723900818772196358780110325035919037267898559886966385585310584249991542671962503675358818569281730443105093040043996116820944947336564485956557680227770199639765359908795 j.val
  caps := ![cap_relativeHlawka330Band1Box0040_0,cap_relativeHlawka330Band1Box0040_1,cap_relativeHlawka330Band1Box0040_2,cap_relativeHlawka330Band1Box0040_3,cap_relativeHlawka330Band1Box0040_4,cap_relativeHlawka330Band1Box0040_5,cap_relativeHlawka330Band1Box0040_6,cap_relativeHlawka330Band1Box0040_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0040_0 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736692932550730682823480414632712876976478226961676930649902976293281442389094344517221405198274793551689188435181972560559319674760376782706170293949775585097790627869819334444361105336473705547630053109627027498917826643837338267957313850851457 (-1075950070644790521/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_1 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736637061882923531477963129200039741968961045064717705416031382370110261514347968362954746654251925011085279021387601657862689830847257723986539262541721843535885765904035963457221766325372834022582339879104059983386264640036721228161891751657601 (-1075933979010246213/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_2 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736742760330457520463819464454107388851655448945631611591451097320572282170346826180857546298186779925503321887149296920797143005330521406062598880032906603518385365559998561485712276303651148501462797310541519657726381237892815708596819004596353 (-537982210438320711/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_3 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736808242315942722377997723903651328810220152647824584470299424068091050331351713610780174026606903580410560416781885189343619826204644994850704890035210589043550514060754519583839182340543898026241562561330812589231660686505310411838796793639041 (-537991631613489309/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_4 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736580696323420616507207134029597168516948847284144801059831862178469689789192162491631856760389362213868840378536988775629659491899218125649264734775920066852860091503021166230294930175014456685359913994957687907223213790230889994282267403460739 (-1075917748427811321/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_5 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736700225691516715283448785383235094470759170862724378035353491904251017552310438375036270005496710758104030578958929030901197996490041253338973340829793912243121966518516204506456381185899452728116222431548630932730615039564346665082476267982979 (-1075952166366484131/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_6 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3737043472153221675776517662112676161334302322452682543762748041397413241559321398012541126370392798487979142237275116210305366319567297751941507261544912716150128698783828388801141806576015781987036310583140628208765275594992578139177175942168836 (-67253187233314011/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_7 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3737284562550060132113011225704086623974085841888556411799106135254609764763602827715640309900840173056268195316899968799945871107876360449734979740237090756686749177114908516770524903995421369962322339913983368439427130560128934935445746785714436 (-215224084088416509/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_8 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736388912767681895748809045147833406191526085814848412395075188268086431492508800409505752991979289623576327408542490495975713735783642407963049615359713949479287056783178795785598253421665595632039536742080595536692483665297487589198769916735617 (-21517250565803583/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_9 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3736962518290497713297942795566634247006542197375850962303878685578919611614275610889871112624516408347355451256458918727689724955846627377870345649064525237911126822325096326590942221049247368245016194773429575567382077456028347286870906471186694 (-43041108159552303/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0040_10 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3729025367126203289199171150492307494751820541230361408176523828402266525346853002936619496161836953873338776917089597529765704347288373368462084745479607990581459505792009238056640956984003598918223381948567774251977468828334261921713488872866055 (-536871126086662893/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0040 : ChartTree 87 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0040_0)
            (.leaf leaf_relativeHlawka330Band1Box0040_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0040_2)
            (.leaf leaf_relativeHlawka330Band1Box0040_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0040_4)
            (.leaf leaf_relativeHlawka330Band1Box0040_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0040_6)
            (.leaf leaf_relativeHlawka330Band1Box0040_7))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0040_8)
        (.leaf leaf_relativeHlawka330Band1Box0040_9)))
    (.leaf leaf_relativeHlawka330Band1Box0040_10)

private def supportIndex_relativeHlawka330Band1Box0040 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0040_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0040.support (supportIndex_relativeHlawka330Band1Box0040 0 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0040_through87 : ∀ j : Fin 23, ((model_relativeHlawka330Band1Box0040.support (supportIndex_relativeHlawka330Band1Box0040 64 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0040 : ∀ j, ((model_relativeHlawka330Band1Box0040.support j).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0040_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0040_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0040_0_valid : leaf_relativeHlawka330Band1Box0040_0.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0040_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_1_valid : leaf_relativeHlawka330Band1Box0040_1.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0040_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_2_valid : leaf_relativeHlawka330Band1Box0040_2.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0040_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_3_valid : leaf_relativeHlawka330Band1Box0040_3.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0040_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_4_valid : leaf_relativeHlawka330Band1Box0040_4.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0040_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_5_valid : leaf_relativeHlawka330Band1Box0040_5.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0040_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_6_valid : leaf_relativeHlawka330Band1Box0040_6.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0040_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_7_valid : leaf_relativeHlawka330Band1Box0040_7.Valid model_relativeHlawka330Band1Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0040_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_8_valid : leaf_relativeHlawka330Band1Box0040_8.Valid model_relativeHlawka330Band1Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0040_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_9_valid : leaf_relativeHlawka330Band1Box0040_9.Valid model_relativeHlawka330Band1Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0040_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0040_10_valid : leaf_relativeHlawka330Band1Box0040_10.Valid model_relativeHlawka330Band1Box0040 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0040) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0040_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0040 : tree_relativeHlawka330Band1Box0040.Valid model_relativeHlawka330Band1Box0040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0040_0_valid,leaf_relativeHlawka330Band1Box0040_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0040_2_valid,leaf_relativeHlawka330Band1Box0040_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0040_4_valid,leaf_relativeHlawka330Band1Box0040_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0040_6_valid,leaf_relativeHlawka330Band1Box0040_7_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0040_8_valid,leaf_relativeHlawka330Band1Box0040_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0040_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0040 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0040.orders model_relativeHlawka330Band1Box0040.signs := by
    simpa only [model_relativeHlawka330Band1Box0040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0040.orders model_relativeHlawka330Band1Box0040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0040.orders model_relativeHlawka330Band1Box0040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0040.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0040_0_valid
    · exact cap_relativeHlawka330Band1Box0040_1_valid
    · exact cap_relativeHlawka330Band1Box0040_2_valid
    · exact cap_relativeHlawka330Band1Box0040_3_valid
    · exact cap_relativeHlawka330Band1Box0040_4_valid
    · exact cap_relativeHlawka330Band1Box0040_5_valid
    · exact cap_relativeHlawka330Band1Box0040_6_valid
    · exact cap_relativeHlawka330Band1Box0040_7_valid
  have hExtra : model_relativeHlawka330Band1Box0040.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0040.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0040.signs i (model_relativeHlawka330Band1Box0040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0040 p (67/20 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n64,support_relativeHlawka330Band1Box0040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0040 valid_relativeHlawka330Band1Box0040
private def model_relativeHlawka330Band1Box0041 : ChartReplay 64 82 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n64 (by decide) (537/377:ℚ) 40967204398797815270525989288424806613340093072681449989407588031765473797051555963074462093140118503441545875506425861959859733243550005630014750316472310593687494041657309442098053321557037486694129583614263654688440887775318104577462032336524377206392565124840957900672982039482493117766149480169949089640633826744462274490442130888491095615771869555277276568444080247011840313585557624008264476282444311252651622004804251485214418553658497642415670195966301865790878795048366933039119019634337490929725752399610747282070836520897721821268244656925436234286678893470095967364244074312329604029282170686394711643812758361938052741544582232557147505543642502444562793620541861020390725356846391740015058592839735414941897436716615521311197740470314376047911096132164855760484899972688491579108449288660019258050241542782981346381521550555977600129889457064284602055670031356635974381173296582025791297786012425097377868031707664450510622956534035999847450716754046729080569754519180522431776474186383469719083278856801332598881859396665126658022142977304813868366784138880133912865935958610594659922993407776343139505073672455169269937436484182207309310267488215788756747034293631554372080255842600928008065859638140681003117031434485479674251582795499362468668882312347287129463414820930063311172727030776205592381325555128825636266416782551080332417042065386940575780545051089021980951187535949213805557937483981680415204228687237247820409829439069355657886637011822926080060188510672857889181782462604158275174893136047173560420432963923098787537093617737826639562389222178895426776649822463808750047372935026821821594359720939671588962996094702126118317095998770928553583135542680626147514883796438345975337599857469322797730302799561443927952360101252993600346781404588176189408556782998618596787925673500010245394424757049595775124395884569674070663523595480765561833213617866481229376483585746228482915832752847014623747989712614089353336469771707081652627335128608302395917015055767822437288239462212560817424524188826423159485554834055770462723650644281048071494427849338922460796800116058425790267380795145373563 j.val
  caps := ![cap_relativeHlawka330Band1Box0040_1,cap_relativeHlawka330Band1Box0040_0,cap_relativeHlawka330Band1Box0040_2,cap_relativeHlawka330Band1Box0040_3,cap_relativeHlawka330Band1Box0040_4,cap_relativeHlawka330Band1Box0040_5,cap_relativeHlawka330Band1Box0040_7,cap_relativeHlawka330Band1Box0040_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0041_0 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736765811864727943917080588775290230005801459258475450184191386301499438485040572885702492047611811866133129430713891834434673619916078773713890438254240927362487024921623048724819124945838009196648488960004105817449014701250258046047337367208192 (-1075971055119261021/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_1 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736511567767542255506643589527512502288728952750205733204242058696730441563919213276173433440220812202591406213988606193455757467663611665743439670331266465606830008914407106616047427231221440314014089807891374664943665653258917450998190837334274 (-1075897841674784807/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_2 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736990492694797579109611290013514789837521090940226428804390092644924638311061609582554977372876812853053390451230986657792203406836268884147295625250255505922546796272978569253725789877926972932615748394805442451992030694898651858755650553643264 (-1076035732100707553/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_3 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736482551485986669620165248563243672941833367925289486320753564258822293690273469208787703463794021559320404323595323823474589687266913503186836524819573431016395376821040997525333158279561197767551192673576065362674858715480115946157225267429634 (-1075889498500011881/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_4 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736538708670038634759691388300898294243812640959410069671451490363148976366977780812070841636710841091929927615201652623100174449195122507303167196613103744155309268370755679899693295405073639099288680384096626073711508439555252142539263514771715 (-1075905670991830837/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_5 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736517272045514078517561396373663572523988659011114139610168189635796473759996342592611610665321352539284979751389568097473634213150668523092501456979933341206393546878546215910190461977476114160041103800059215922589104032938252603779484461039875 (-1075899475520258007/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_6 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3737144430059244866961761413066482364327802586528293673845324447808510822187574065736869222960295199091186814962065913338536734857260114555261190829576237217089716580712235214766630707289374009326343120185090953401954393695633553372088269539901699 (-1076080068309126749/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_7 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3737322955726912421810329778671769690607230989548679915994558107463832959923195731199007601322725444529978809869614394717105060711915314253169645626441860644188121294246456140716353117003963839560708984288590937616489384562406543050968382434705667 (-538065735612831137/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_8 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3735779883418191271933334491013601101783535911522762751900116271940821583993664542000980878871753017153919411902377309717689660720328242760663129958246411769853965516305615109421968824583585007516828282584626143129173040284427895719909076987129986 (-33615223936900011/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_9 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736928579138911121336963686670048228315463842718791644273508929122388576053877623881265441393900043923012372775373066753613849819062185508574423894935850254921616999426815400750136285141337207505251848210081079090786231503956927367087300352147718 (-538008958368724019/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_10 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3736969003976410553487013089142236143022792343851753573658708140327102719209982015752366399979821504254371346076075284976902265107149145249679770359228788840123568334843189369486656907308546234958473286124021388481460980374645002277683570921701635 (-1076029562689816687/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0041_11 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3731605029162992723443509368427742952700074695159187930372991557768947365243334804757220305312312998083973805213725516139178380206685981224679126710927005934930933160806886781296992125858704476290263919385930391942388649413747803707658997747085442 (-21489701238691953/5000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0041 : ChartTree 82 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0041_0)
            (.leaf leaf_relativeHlawka330Band1Box0041_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0041_2)
            (.leaf leaf_relativeHlawka330Band1Box0041_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0041_4)
            (.leaf leaf_relativeHlawka330Band1Box0041_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0041_6)
            (.leaf leaf_relativeHlawka330Band1Box0041_7))))
      (.leaf leaf_relativeHlawka330Band1Box0041_8))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0041_9)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0041_10)
        (.leaf leaf_relativeHlawka330Band1Box0041_11)))

private def supportIndex_relativeHlawka330Band1Box0041 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0041_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0041.support (supportIndex_relativeHlawka330Band1Box0041 0 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0041_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band1Box0041.support (supportIndex_relativeHlawka330Band1Box0041 64 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0041 : ∀ j, ((model_relativeHlawka330Band1Box0041.support j).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0041_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0041_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0041_0_valid : leaf_relativeHlawka330Band1Box0041_0.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0041_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_1_valid : leaf_relativeHlawka330Band1Box0041_1.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0041_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_2_valid : leaf_relativeHlawka330Band1Box0041_2.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0041_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_3_valid : leaf_relativeHlawka330Band1Box0041_3.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0041_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_4_valid : leaf_relativeHlawka330Band1Box0041_4.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0041_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_5_valid : leaf_relativeHlawka330Band1Box0041_5.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0041_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_6_valid : leaf_relativeHlawka330Band1Box0041_6.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0041_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_7_valid : leaf_relativeHlawka330Band1Box0041_7.Valid model_relativeHlawka330Band1Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0041_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_8_valid : leaf_relativeHlawka330Band1Box0041_8.Valid model_relativeHlawka330Band1Box0041 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0041_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_9_valid : leaf_relativeHlawka330Band1Box0041_9.Valid model_relativeHlawka330Band1Box0041 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0041_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_10_valid : leaf_relativeHlawka330Band1Box0041_10.Valid model_relativeHlawka330Band1Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0041_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0041_11_valid : leaf_relativeHlawka330Band1Box0041_11.Valid model_relativeHlawka330Band1Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0041_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0041 : tree_relativeHlawka330Band1Box0041.Valid model_relativeHlawka330Band1Box0041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0041_0_valid,leaf_relativeHlawka330Band1Box0041_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0041_2_valid,leaf_relativeHlawka330Band1Box0041_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0041_4_valid,leaf_relativeHlawka330Band1Box0041_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0041_6_valid,leaf_relativeHlawka330Band1Box0041_7_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0041_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0041_9_valid,⟨leaf_relativeHlawka330Band1Box0041_10_valid,leaf_relativeHlawka330Band1Box0041_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0041 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0041.orders model_relativeHlawka330Band1Box0041.signs := by
    simpa only [model_relativeHlawka330Band1Box0041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0041.orders model_relativeHlawka330Band1Box0041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0041.orders model_relativeHlawka330Band1Box0041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0041.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0040_1_valid
    · exact cap_relativeHlawka330Band1Box0040_0_valid
    · exact cap_relativeHlawka330Band1Box0040_2_valid
    · exact cap_relativeHlawka330Band1Box0040_3_valid
    · exact cap_relativeHlawka330Band1Box0040_4_valid
    · exact cap_relativeHlawka330Band1Box0040_5_valid
    · exact cap_relativeHlawka330Band1Box0040_7_valid
    · exact cap_relativeHlawka330Band1Box0040_6_valid
  have hExtra : model_relativeHlawka330Band1Box0041.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0041.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0041.signs i (model_relativeHlawka330Band1Box0041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0041 p (67/20 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n64,support_relativeHlawka330Band1Box0041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0041 valid_relativeHlawka330Band1Box0041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(537/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0041 p ha hb X h he ht

#print axioms solution
