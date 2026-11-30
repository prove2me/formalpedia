-- Prove2me | solution 1 for Hlawka320.b1r56p57
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:45:43.803136+00:00
-- url     : https://prove2.me/submissions/44868a90-a8f7-441a-ba36-9e74ea7ff137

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

def gridExponentsRelative263d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112469456857, 10112469456860), (10225320702592, 10225320702595), (10338552081415, 10338552081418),
  (10452161957323, 10452161957326), (10566148713717, 10566148713720), (10680510753026, 10680510753029), (10795246496341, 10795246496344),
  (10910354383062, 10910354383065), (11025832870555, 11025832870558), (11141680433807, 11141680433810), (11257895565109, 11257895565112),
  (11374476773726, 11374476773729), (11491422585595, 11491422585598), (11608731543014, 11608731543017), (11726402204353, 11726402204356),
  (11844433143758, 11844433143761), (11962822950877, 11962822950880), (12081570230582, 12081570230585), (12200673602699, 12200673602702),
  (12320131701754, 12320131701757), (12439943176709, 12439943176712), (12560106690722, 12560106690725), (12680620920898, 12680620920901),
  (12801484558055, 12801484558058), (12922696306491, 12922696306494), (13044254883758, 13044254883761), (13166159020443, 13166159020446),
  (13288407459948, 13288407459951), (13410998958285, 13410998958288), (13533932283864, 13533932283867), (13657206217296, 13657206217299),
  (13780819551194, 13780819551197), (13904771089980, 13904771089983), (14029059649698, 14029059649701), (14153684057830, 14153684057833),
  (14278643153115, 14278643153118), (14403935785374, 14403935785377), (14529560815335, 14529560815338), (14655517114469, 14655517114472),
  (14781803564819, 14781803564822), (14908419058844, 14908419058847), (15035362499259, 15035362499262), (15162632798876, 15162632798879),
  (15290228880461, 15290228880464), (15418149676578, 15418149676581), (15546394129446, 15546394129449), (15674961190799, 15674961190802),
  (15803849821742, 15803849821745), (15933058992618, 15933058992621), (16062587682873, 16062587682876), (16192434880925, 16192434880928),
  (16322599584034, 16322599584037), (16453080798177, 16453080798180), (16583877537926, 16583877537929), (16714988826322, 16714988826325),
  (16846413694764, 16846413694767), (16978151182884, 16978151182887), (17110200338438, 17110200338441), (17242560217193, 17242560217196),
  (17375229882816, 17375229882819), (17508208406769, 17508208406772), (17641494868198, 17641494868201), (17775088353835, 17775088353838),
  (17908987957891, 17908987957894), (18043192781960, 18043192781963), (18177701934919, 18177701934922), (18312514532832, 18312514532835),
  (18447629698855, 18447629698858), (18583046563144, 18583046563147), (18718764262764, 18718764262767), (18854781941598, 18854781941601),
  (18991098750260, 18991098750263), (19127713846008, 19127713846011), (19264626392662, 19264626392665), (19401835560517, 19401835560520),
  (19539340526261, 19539340526264), (19677140472900, 19677140472903), (19815234589673, 19815234589676), (19953622071975, 19953622071978),
  (20092302121286, 20092302121289), (20231273945088, 20231273945091), (20370536756800, 20370536756803), (20510089775696, 20510089775699),
  (20649932226844, 20649932226847), (20790063341026, 20790063341029), (20930482354677, 20930482354680), (21071188509812, 21071188509815),
  (21212181053964, 21212181053967), (21353459240113, 21353459240116), (21495022326626, 21495022326629), (21636869577193, 21636869577196),
  (21779000260762, 21779000260765), (21921413651482, 21921413651485), (22064109028636, 22064109028639), (22207085676590, 22207085676593),
  (22350342884729, 22350342884732), (22493879947400, 22493879947403), (22637696163856, 22637696163859), (22781790838201, 22781790838204),
  (22926163279337, 22926163279340), (23070812800904, 23070812800907), (23215738721234, 23215738721237), (23360940363292, 23360940363295),
  (23506417054631, 23506417054634), (23652168127337, 23652168127340), (23798192917979, 23798192917982), (23944490767564, 23944490767567),
  (24091061021483, 24091061021486), (24237903029467, 24237903029470), (24385016145539, 24385016145542), (24532399727968, 24532399727971),
  (24680053139223, 24680053139226), (24827975745929, 24827975745932), (24976166918820, 24976166918823), (25124626032700, 25124626032703),
  (25273352466397, 25273352466400), (25422345602720, 25422345602723), (25571604828420, 25571604828423), (25721129534146, 25721129534149),
  (25870919114407, 25870919114410), (26020972967532, 26020972967535), (26171290495627, 26171290495630), (26321871104542, 26321871104545),
  (26472714203828, 26472714203831), (26623819206702, 26623819206705), (26775185530006, 26775185530009), (26926812594178, 26926812594181),
  (27078699823207, 27078699823210)
]

def supportGridRelative263d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative263d80n128[i.val]!⟩

theorem supportGridValidRelative263d80n128 : supportGridRelative263d80n128.Valid (263/183:ℚ) (263/183:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (105/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94085906633/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (10154204147/62500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494085906633/400000000000 : ℝ) ^ (105/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494085906633/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(105/32:ℚ)) ⟨494085906633, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2795364065869/2000000000000 : ℝ) ^ (105/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2795364065869/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(105/32:ℚ)) ⟨2795364065869, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (105/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32545027/27300000:ℚ),(10198753/4550000:ℚ),(71317/100000:ℚ),(94085906633/400000000000:ℚ),(10154204147/62500000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560570_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26523/10000000:ℚ),(26523/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_0_valid : cap_relativeHlawka320Band1BoxCap560570_0.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_0) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246813056791/1250000000000:ℚ),(265029/100000000:ℚ),(1152437/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_1_valid : cap_relativeHlawka320Band1BoxCap560570_1.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_1) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26523/10000000:ℚ),(321263/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_2_valid : cap_relativeHlawka320Band1BoxCap560570_2.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_2) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246813056791/1250000000000:ℚ),(1152437/50000000:ℚ),(265029/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_3_valid : cap_relativeHlawka320Band1BoxCap560570_3.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_3) (p:=(105/32:ℚ)) (caps:=![⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(321263/25000000:ℚ),(26523/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_4_valid : cap_relativeHlawka320Band1BoxCap560570_4.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_4) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1989809944583/2000000000000:ℚ),(2303141/100000000:ℚ),(2303141/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_5_valid : cap_relativeHlawka320Band1BoxCap560570_5.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_5) (p:=(105/32:ℚ)) (caps:=![⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994900892083/2000000000000:ℚ),(256817/20000000:ℚ),(1152437/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_6_valid : cap_relativeHlawka320Band1BoxCap560570_6.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_6) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560570_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(321263/25000000:ℚ),(321263/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560570_7_valid : cap_relativeHlawka320Band1BoxCap560570_7.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560570_7) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560570 : ChartReplay 128 135 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n128 (by decide) (263/183:ℚ) 495203057301042272091846611592235692784804957479257646499335507258671677938322204948426210700155844610221109250493913919064654683351392813453905527555780725020228392639614293378712069935286690640781831574181215046653388605004386677265638444951363223059256169151368505347859414588092149906112612355281803397340197725220166443804442021772243983095392266565115312459349046951468283650800958157140868408606718649980962804539773879544670813039811948057714721854016525391400537362295999648133125330680775427038269411677035337049616535660171373796218829624245272516853663830075935242611655041187607481177437722728736244918761392450872426091921734344443671309192904269189211738017463329824139550905638504840976152851841335909613336379223683395274245760985898543473339178461559607753807391930435134207448911976431353862781270511229581859898662229567797117100192007375093227194277496129597390822282981971788259288103592527977911130249188625363093734317886313589659743913724150183596948460870964362948601976717496873827803224507156811643397691611371006271514009269021909917127528688011902145783510343419358490596250181691836805087674035647168852656185719575946210016862703663114011395455831658727410086368561031250383867376097209397040867728563381552696062084347987610047595284584065086817716715209514482945063875868894655660802205933937959203567956399154055666371229019808445509984716070368324261992624697504715874974647968513574960048051569537095705698245350897958629212603085333043290218440854986495247440297213024489193603421781340284607120485732692854225838445146301789596583288624308974841292255796710222411789928123886104030294265428884055816002272334528897762541174719362673144935288701111182898762610463301792825397325305025372858462144333399811279916690405837851797583891275226635732659039579236978183876143957573491598719558369260034378151937430660163836060387581655422994777395876809424024817874293133548665269306270104893036727871659140369923805530049511849052724203813971213683992932206085710939335006004444406796278142706294685997524828758607762404818466940296113342671068751508105200126150405167612191541170510102040870617320825860200865038454444057790490370612026475393145473840026002044962567797996271800505765317313754024514156032862994615753733904448004981765280154777386710609570746764331392440436099894365328736324586456518039174605329607657187199579265065334570712326245735445944643476922246284824745728673652167115571277439161497514422679866209835882994918648997442681932641321670123280748734269825339123169545569918625323646663615246002620277500921822039605009284527383770802448262841455382873373102743293244509286292050396803587619329444724521509806520500597866286009628808572273478292798494216862494794591412256203443800114781281176638750247114738164852619844944848440593845052257779175524839855391971744280313577875197652005991893577912793578715186288240371295537534544121528980554304488145355141871780616766398421042792167214971448515456447907727115381041783938717934494347587741766956915632873176760790932376576764652371098963842523212242407912069682946908255325097193430448028609010704868987841861617123936504104798642300005069547992793187461367859642870160796876374910331591255168014223555137559832532700595137026891363807943470449562735762503508817837070105727840725784801204690682213224262528347245493379302683714202361636500155945254624279442185945468780216898688148711511162193864327587732975658254305459966653759969670992241120650199197011345112879500101281650499380068 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560570_0,cap_relativeHlawka320Band1BoxCap560570_1,cap_relativeHlawka320Band1BoxCap560570_2,cap_relativeHlawka320Band1BoxCap560570_3,cap_relativeHlawka320Band1BoxCap560570_4,cap_relativeHlawka320Band1BoxCap560570_5,cap_relativeHlawka320Band1BoxCap560570_6,cap_relativeHlawka320Band1BoxCap560570_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560570_0 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603926539975493320151989031955952889274755700174041666159575507343114408915753435445561822940488725000663069467098106287766188739964928816764875332971773268736632468890196136282993469057374370145469605358075764836190062783429570572593245030748416 (-94432617269505282248031/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_1 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603591706672623791343779005035552423063079934297957738050436513938783614256825059316660349522234413692187262687878824363862079336320334440557933374741352024191184528053402211587256523927539757935587723672726862234464041096768549223145513540460673 (-188847692073739563355137/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_2 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3605543585569329364575968547212061095268213613649874374595055855516761772004336318008259700271820227982996336256995011580709784905823098614484240711984909731570687245124397347191725033636003142923461968421742559791124844506182268010364507669495937 (-23618747241724830328521/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_3 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603654036979412190343901135879286946773823963955785413792663774358417433919937215894279805037170508513231815081064760698318294184890692038274600638143293312504487154201808726150743570713301947726105583130891351000272637677178928734863346890739968 (-18885095472235353237423/4550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_4 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603600927286331832218807661013777803031343814413550074198792895913359515578041203457048982034873103059693023694295521200235955220665148216382788966880283108898574570562642190201322719696099608981279205573912172431743534155135348438302784727273601 (-23606021977703860828521/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_5 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603549328315270598288600488451172448701190833540739518065886631375522061039162103588270186584884120529844314925447583493270240719158451397058932826961385663113314549430214433812587092576487137711991636780692194958206467938463777367522777192042625 (-188845467286432200251199/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_6 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603548937611300005773390610844877485709217656348644749086739336375306136934221997954725509658854636075298401219363240878031445047689925556871556081018549750692186107108929179343770597865177860451079261760541300498708134929844544346151691095081089 (-23605681051044064378521/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_7 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3605490736345562214092787107445125852729637237243658004472289626682568962725020672454887665882826396916353746972896903561706115068079294477145028957964888049333728229740237254577820871706473636379995960521861901500987255677463197511326027437199488 (-23618401141670459803521/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_8 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3605522669883432542020258880180180459470156409915734256101251814791080565897850696448478638184352194828689683063278120558795659024689248444616732969226927216354113984276215645015970044752456470423167007864427573588714584937123547898655856434548864 (-23618610199007341677729/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_9 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603796930444953928163819068603934251261284004174035862842788854857113198795290647578815124179248287897430885342256502170914203835939533360889762815095468572486866251915609947459251364469973579114280507718736539624945244144413522146236593866838277 (-188858446141608527123031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_10 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603830322610981233405976080587242672384548504622463738910883240731187686897624884127892058408888244217022917001137595946792860824245152508989599234296021281601298097837980369668055103777389199236026898676793157796876222670385014626036989317648645 (-188860195919568370673031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_11 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603914480246264833199908928242613848119263067414189171408175002075206948503030706076798277547445494651748481350290309118830965189498515680087373767237835325474861650394835640377024836783021024971069880675624143057579975200846809729197459638358277 (-23608075410716324616021/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_12 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3604008066870707479630713710723706962050776518201064130613223672261391279462688703192704759712495903073341422606091843988403448218907766467867507811419457996976178327334831123352182267324729196220718912162439466085756288266506252940830494456582405 (-188869505982327621883533/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_13 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3605283949757349352563972197673668573940500570803244581853217324698494646329581855603100914433438928742827379551181691165665796809453822242364049314088707773114530909036627851438174240381883736756020568429533181142332527607148688560966716979450114 (-188936369893948988423031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_14 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603224054236217203752984718293853757975958064245617888240969632030911660265832946098887059799153843345044511479634869785244624970902304379430147137516983894127566457320444922765354765154843012906383221555705581168360081327832364755809666468462720 (-5900888218678889241903/1421875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_15 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3603830322610981055816281770132591987470886311175444432850952370756395066378186221605841961154856029497922971315293162106726158380390825375505032447007197398871533654010893943404296586217774697918906529358372108503522796774437649856131802601656581 (-18886019298388674562677/4550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560570_16 : ReplayLeaf 135 8 := (decodeReplayLeaf 16 3598969704746450958582237854730548044896119225901601754464205779111040019772406450865780900582313287502833121363861989786750268340610480437639654552544162470631516144386334453068698160665581320552611078799068888365460991002550919338721157570400519 (-11787841952049586455681/2843750000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560570 : ChartTree 135 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560570_2))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_4))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_6))))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560570_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560570_8))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_10))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560570_12)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560570_13)
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560570_14)
          (.leaf leaf_relativeHlawka320Band1BoxCap560570_15))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560570_16)

private def supportIndex_relativeHlawka320Band1BoxCap560570 {n : ℕ} (start : ℕ) (h : start+n≤135)
    (j : Fin n) : Fin 135 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560570_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560570.support (supportIndex_relativeHlawka320Band1BoxCap560570 0 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560570_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560570.support (supportIndex_relativeHlawka320Band1BoxCap560570 64 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560570_through135 : ∀ j : Fin 7, ((model_relativeHlawka320Band1BoxCap560570.support (supportIndex_relativeHlawka320Band1BoxCap560570 128 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560570 : ∀ j, ((model_relativeHlawka320Band1BoxCap560570.support j).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560570 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560570_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560570 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560570_through128 a
    rwa [hEq] at hValid
  by_cases ht135 : j.val<135
  · let a : Fin 7 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560570 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560570_through135 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560570_0_valid : leaf_relativeHlawka320Band1BoxCap560570_0.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560570_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_1_valid : leaf_relativeHlawka320Band1BoxCap560570_1.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560570_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_2_valid : leaf_relativeHlawka320Band1BoxCap560570_2.Valid model_relativeHlawka320Band1BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560570_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_3_valid : leaf_relativeHlawka320Band1BoxCap560570_3.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560570_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_4_valid : leaf_relativeHlawka320Band1BoxCap560570_4.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560570_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_5_valid : leaf_relativeHlawka320Band1BoxCap560570_5.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560570_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_6_valid : leaf_relativeHlawka320Band1BoxCap560570_6.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560570_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_7_valid : leaf_relativeHlawka320Band1BoxCap560570_7.Valid model_relativeHlawka320Band1BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560570_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_8_valid : leaf_relativeHlawka320Band1BoxCap560570_8.Valid model_relativeHlawka320Band1BoxCap560570 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560570_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_9_valid : leaf_relativeHlawka320Band1BoxCap560570_9.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560570_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_10_valid : leaf_relativeHlawka320Band1BoxCap560570_10.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560570_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_11_valid : leaf_relativeHlawka320Band1BoxCap560570_11.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560570_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_12_valid : leaf_relativeHlawka320Band1BoxCap560570_12.Valid model_relativeHlawka320Band1BoxCap560570 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560570_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_13_valid : leaf_relativeHlawka320Band1BoxCap560570_13.Valid model_relativeHlawka320Band1BoxCap560570 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560570_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_14_valid : leaf_relativeHlawka320Band1BoxCap560570_14.Valid model_relativeHlawka320Band1BoxCap560570 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560570_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_15_valid : leaf_relativeHlawka320Band1BoxCap560570_15.Valid model_relativeHlawka320Band1BoxCap560570 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560570_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560570_16_valid : leaf_relativeHlawka320Band1BoxCap560570_16.Valid model_relativeHlawka320Band1BoxCap560570 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560570) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560570_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560570 : tree_relativeHlawka320Band1BoxCap560570.Valid model_relativeHlawka320Band1BoxCap560570 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560570_0_valid,leaf_relativeHlawka320Band1BoxCap560570_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560570_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560570_3_valid,leaf_relativeHlawka320Band1BoxCap560570_4_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560570_5_valid,leaf_relativeHlawka320Band1BoxCap560570_6_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560570_7_valid,leaf_relativeHlawka320Band1BoxCap560570_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560570_9_valid,leaf_relativeHlawka320Band1BoxCap560570_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560570_11_valid,leaf_relativeHlawka320Band1BoxCap560570_12_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560570_13_valid,⟨leaf_relativeHlawka320Band1BoxCap560570_14_valid,leaf_relativeHlawka320Band1BoxCap560570_15_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560570_16_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560570 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560570.orders model_relativeHlawka320Band1BoxCap560570.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560570,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560570.orders model_relativeHlawka320Band1BoxCap560570.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560570.orders model_relativeHlawka320Band1BoxCap560570.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560570.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560570_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560570.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560570.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560570,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560570.signs i (model_relativeHlawka320Band1BoxCap560570.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560570 p (105/32 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n128,support_relativeHlawka320Band1BoxCap560570,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560570 valid_relativeHlawka320Band1BoxCap560570
private def cap_relativeHlawka320Band1BoxCap560571_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1994900892083/2000000000000:ℚ),(1152437/50000000:ℚ),(256817/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560571_7_valid : cap_relativeHlawka320Band1BoxCap560571_7.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560571_7) (p:=(105/32:ℚ)) (caps:=![⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560571 : ChartReplay 128 83 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n128 (by decide) (263/183:ℚ) 3178290881389328690175087293596726990980755708427513849278673657727738841135958910166977727831472946244584789377756758287231363828122549480817824744623282201119541201994978693017852641352399967890657098301705004634833189401019012671763967314665263820540799279437162187484573442018384708124049900965288612375255181769522586210395693029558666154004735520701386078403741596408571220298546245877677455820711282913896434047833864235371474073815310362183559548168750156699970916333559342708107254397229437391253925153384551413682358996736532859687807578540388637829755450036454400374888480647665580941808108929138121268248702981463035858109919565586596609496348672998924110335707044026106807445425691964183764393477935714621378772494360564580618411737853428618099447909279240292277632055196071136596114515246938973649289720752353028577792863373575769578772877020696536934217434925904291110530029199717010234239415846715565278517861448812899339045882964326820036144716427958704684474160860265407165285767381070261408754179756776652252334706907859987229257794956209090993877125295053239972818736249291242768239250089491461643500297452755767145031845047291822305542651688476839894816900308458037725297177707862664608644700949495640258070433202828668230502563454154062688577145940274773358096928830359458618851623538519167356083484620642643629371361814233768146611047275281779409476354697122918317597911881971470998978739816164205018471374244483114466906517398129307416073518663822135522090610699617933094420263358453442976131104849000930757645307840466775004496339068892169680291325681124443460899436992147664304123784041350650537465227730722674031889324537251796159576003617190860122927128728399079109796949849529918701059915882736397238290447577151204558737894138830101609885380149907819918066146830365802434848375590073442062959706608982248460375999623044255371214423524098039318617142431314469812240781673280466210016946015841628862155423219088297393155286800435815996356709196781256467294512831883896417590043876421684555889624710404859221029888136256979809915692987287777200159934491194327684653628614789151457462766348489090226526671478334797136980980 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560570_0,cap_relativeHlawka320Band1BoxCap560570_2,cap_relativeHlawka320Band1BoxCap560570_3,cap_relativeHlawka320Band1BoxCap560570_4,cap_relativeHlawka320Band1BoxCap560570_1,cap_relativeHlawka320Band1BoxCap560570_6,cap_relativeHlawka320Band1BoxCap560570_7,cap_relativeHlawka320Band1BoxCap560571_7,cap_relativeHlawka320Band1BoxCap560570_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560571_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3604869647266843799790946911479525600987020753841162302196389288064390606450670078107249240208341330315176155355313443912871653053669009965985308271512279361570189692873048757620394908662567252659046317366975399508022727947736088142088123218694400 (-188914661313571574919093/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3604028878368879585100049897584346002684714287976942702559195972800635550421677132869285565610528016113738075058758079198893569880792152946251746977744398053702785109236632591433800199652778954728923027551701451345467086712115510491323763440988288 (-188870598598876938751199/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3602787273243931871998707094522129684470541247090420830254705962885636687216906884599074982953339658396686762528565810239796163929672418305200373639905003369345317840304968030035034954855549716863863939641778658353876817840103680323124523553558787 (-188805532584888184623031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3599441023969744459971467077742669558629843544268051919804382003267896587696279952127352879827458629115223211421806962342109733982498802083717407881808579159460595010683532764091132590702059906520446011502799265736562123894566914348916784952651906 (-3772603517573285049/910000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3605511704125321901220043388952081273657667783465000472011821549846717285642889036814680066764454798917580162364224486985907458570631633255885797292987529196836252243073241348548737622867089420240678445583751459410936357754891725140560986968723718 (-188948307705368977423031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3604538200065052827383391726877446594743028000976537955704791003899012422054329367312766656404048100152632388092178642511742748574241603613320266003553422614983687869965657797994766403085219404241294965701450460245057903356239633195983246658146560 (-94448647180757180001969/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3602977780500033552456309460738813105198134323988290957995722238357006524497348840296480907489299966887091553182533227363805812378894686985489338508408108672622750015985294992203909939104508688799311217579927471168156248700031780657753858632429696 (-236019395840820741/56875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3604272026473296776540753193765814531348678437798509815177743434338972267897301954340343991042390265055762431705973711708302713437273770230237112791505867380085167339815147157649106304473860485363410729175394960651291638051379039916041948949942531 (-188883340279100065151199/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3604883738656719128023566317635426243236073655788744189854335013668415252227849368120514966825270755280053342469175460261997229075643598151729417947419270193332021481409250873442093274292651021840540001775342080759364789925233081258678197973717251 (-188915401925579392476969/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3603316286420227911499794077363399363040307910404238219738241496989606201225530332890310034373711516078076975118010001842883508370022310841898296795133319107595084950962691244108887946880997869953914741497347819342785147525540094666647583609360643 (-47208313615391930776641/11375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3605289028908967628502695804648882824785338029401179044801885664496016321460760167745045837647205533051324537187980476563274327510632800284471615930888234216795869912277120523707036923321175383266948688267824457492455462175997866333457895860662402 (-11808540118587061018181/2843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3605086774486814618092596744076647865585215737253289179675986800444130855242525742396205463719505693245532480524890838009578956330764363870755490798692494437768645797946509546685514333387334471276633553393909140226828415997045170808536257647382784 (-188926038492583006105137/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3603371974759514771508708727895304027657948951536890671075728405297724048230239537013987187040462292853310150535813335391031627135144529625572309311431238154197135829277533380569343190159359694315803889467549519278868996175267289784591012291006592 (-188836175408390546696033/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_13 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3605414392789692672200782223123411282625329434693252236785198578351721079978756374782270490791869871157508692633148865210224544934194725071921909931031801254050559725157973925850796251917415825909781795237998067453317278863700014833238949209608451 (-11808950363617638786931/2843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560571_14 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3605182757428943580270434559762599352615683038847023966255953407296135446096039572708085353781412524892977738134502088813899568709472984881990945947129436158422745044206304925824073927674307675301765195111654277984327333018015842485833095310049410 (-1889310685675059201/455000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560571 : ChartTree 83 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560571_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560571_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560571_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560571_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560571_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_7))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560571_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560571_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560571_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560571_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560571 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560571_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560571.support (supportIndex_relativeHlawka320Band1BoxCap560571 0 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560571_through83 : ∀ j : Fin 19, ((model_relativeHlawka320Band1BoxCap560571.support (supportIndex_relativeHlawka320Band1BoxCap560571 64 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560571 : ∀ j, ((model_relativeHlawka320Band1BoxCap560571.support j).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560571 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560571_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560571 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560571_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560571_0_valid : leaf_relativeHlawka320Band1BoxCap560571_0.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560571_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_1_valid : leaf_relativeHlawka320Band1BoxCap560571_1.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560571_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_2_valid : leaf_relativeHlawka320Band1BoxCap560571_2.Valid model_relativeHlawka320Band1BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560571_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_3_valid : leaf_relativeHlawka320Band1BoxCap560571_3.Valid model_relativeHlawka320Band1BoxCap560571 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560571_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_4_valid : leaf_relativeHlawka320Band1BoxCap560571_4.Valid model_relativeHlawka320Band1BoxCap560571 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560571_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_5_valid : leaf_relativeHlawka320Band1BoxCap560571_5.Valid model_relativeHlawka320Band1BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560571_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_6_valid : leaf_relativeHlawka320Band1BoxCap560571_6.Valid model_relativeHlawka320Band1BoxCap560571 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560571_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_7_valid : leaf_relativeHlawka320Band1BoxCap560571_7.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560571_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_8_valid : leaf_relativeHlawka320Band1BoxCap560571_8.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560571_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_9_valid : leaf_relativeHlawka320Band1BoxCap560571_9.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560571_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_10_valid : leaf_relativeHlawka320Band1BoxCap560571_10.Valid model_relativeHlawka320Band1BoxCap560571 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560571_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_11_valid : leaf_relativeHlawka320Band1BoxCap560571_11.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560571_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_12_valid : leaf_relativeHlawka320Band1BoxCap560571_12.Valid model_relativeHlawka320Band1BoxCap560571 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560571_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_13_valid : leaf_relativeHlawka320Band1BoxCap560571_13.Valid model_relativeHlawka320Band1BoxCap560571 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560571_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560571_14_valid : leaf_relativeHlawka320Band1BoxCap560571_14.Valid model_relativeHlawka320Band1BoxCap560571 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560571) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560571_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560571 : tree_relativeHlawka320Band1BoxCap560571.Valid model_relativeHlawka320Band1BoxCap560571 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560571_0_valid,leaf_relativeHlawka320Band1BoxCap560571_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560571_5_valid,leaf_relativeHlawka320Band1BoxCap560571_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560571_8_valid,leaf_relativeHlawka320Band1BoxCap560571_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560571_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560571_11_valid,leaf_relativeHlawka320Band1BoxCap560571_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560571_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560571 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560571.orders model_relativeHlawka320Band1BoxCap560571.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560571,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560571.orders model_relativeHlawka320Band1BoxCap560571.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560571.orders model_relativeHlawka320Band1BoxCap560571.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560571.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560570_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560571_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560571.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560571.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560571,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560571.signs i (model_relativeHlawka320Band1BoxCap560571.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560571 p (105/32 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n128,support_relativeHlawka320Band1BoxCap560571,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560571 valid_relativeHlawka320Band1BoxCap560571
private def model_relativeHlawka320Band1BoxCap560572 : ChartReplay 128 128 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n128 (by decide) (263/183:ℚ) 30992544484956728934691047447489741437528089765706380960745690577175202473409385854581803959061113876945842828977315706906729139952537593320631874756796637280577835725599628088042186566591495089128890325704520056118749435064360866004285905026674889468662749932167953516127100850689227369490657241523170726579112428971204520001820324162502581238345706985838663731838704891449174356884920049583087233734009472889262738480820377920300982010468024536073764813260776673723204026996981202789192120607227057130840440971473423540065734976776330618599407553023282941316469173873497101547450329374825388035766282674388029523544394343379714616837945289672778817212796080885077566872133804037486076865834347100613258227489072843260225964339342636119991781923684825606692375990976091687646524174905452756646312561250314990642884517301903749648523758326745211861859948221390767267573342084539387100342506067347957135435228363069948302781515929921591226232822619226457376967052616067504076691558693175238520483983531880145230613061799100153694811003179198281798502757462240916291660687864294034022905568590623096906933424895312362818387296362581561580507873281400343340929686795425641205568937622534950850531375706365962361455460346366015396400462641166014226616912075580152211094822408607604709500897684529199088543552697689524267062545560346060588686679037632845228864263670487633382375385325508760153280081352544579027824534068435483201156217222617535780725496058061068316447729145417078597432214437414298512965951542881295993007239356583583067855728913074990421979940024170989841160611470220260294511990911896535755481272276567357176580840792457890571944209649794240790497910974203917481100155214452476867727820380099876800471652154465464751981215439953699190052499429210568229480246137115741964116673583118747251408323887217223854175529139159115410520652982425364441991399330671758687644107168718865504359940871034517928903559798095046147444388859037040369145529869458828731721736541921730595788366491485067261610984574073179834169045685830266938482238454865678732057103297489896347518270480119759582043548324378458880023693183138520108893637624556732232809910726412065564313428141774498346154156650399082983695716078849664732324920820265849723240840359221578724254468789744147868760613983245954341212410976545444137720436023020644810038917864513389165740794041347516376647463331703924926306340553196624954994713664816123827602057370449064728101361595490851285164856741592218434437136441927293502495656332682875308723520139174284646835685376047913027505892954537896431138959748616334770909973289121552823154744528786446234784684202640328147456815312495601057508416202436843634311160362518693200905667076767876027896191187539030339863923672575572178460741322952762449175169782061387610042488123866450624345844801580102172793419468017059312012045321104739978594033678091994730529116105470454913662823411959756197736799865608778896329033438331096406923534712700245424241765958296596004996639765439875283325025829349647976517121399980901673899808328034377554532619342381618840695502280585533885011830538271992860548900496542876871476354236904550478099463167707073854274936205919281387813663735919329548134145519520261930074294082538616565900019429910544690380669405277676835671310901439228328408216506066073783872659308691648508 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560570_0,cap_relativeHlawka320Band1BoxCap560570_1,cap_relativeHlawka320Band1BoxCap560570_3,cap_relativeHlawka320Band1BoxCap560570_2,cap_relativeHlawka320Band1BoxCap560570_4,cap_relativeHlawka320Band1BoxCap560570_5,cap_relativeHlawka320Band1BoxCap560570_6,cap_relativeHlawka320Band1BoxCap560570_7,cap_relativeHlawka320Band1BoxCap560571_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560572_0 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603946283549477845924181786654817090051089969184268324050044855753628800665050981514133119951671449593003434425197235606328885249602645889181568332099825375888157925342048823003831320633269738224990072943940257540765707657898134133297200477802752 (-944331352112394387/227500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_1 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603851290390740611423509983045243650838687371032597089090730851042679027767812346660520193857481734226425951550970810896661799606895926427686435014193309671596855209465433473823120182414500976878313525432437270951379578574749081964905049842815232 (-188861290127988372048801/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_2 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3605547388421310557761200386186236859836079836117396198753004979523487140598717920510838450452368730053354935939691465046166164360796700624067774212215153357542896196381649159809145417596793159518951153490257878748518603080530246133631791803670656 (-944750876503253961/227500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_3 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603685110968546961757329518215506492757830238613165403166627110983394578894187672714026988611620863695790839003107086508852396534889378442418657436296960890300415628208777310636433262332917786150454503324107864636253425947931573399385205307904256 (-94426291535863688973031/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_4 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603684694217644904526919313158409784603582621032195321952821460710581641075431147184492750987444890143536429677621868609363859587632043114696148474884387924664552905808604997978264150609376316688496312569831219212229608874665191364578773873758464 (-188852563229057283/45500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_5 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3605520455894265028445679342172747784187410147508139320465936822182919084165078841745507900852677940204162814953364714553934411354316670108156732890996512672574268892249230592984469208213886805702419602232968136586512576431228898174830071945138434 (-188948768762970241998801/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_6 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603852149939476104200823914315320306527455935475181397463008702377011313509810455625079694625130501649266561127680450392450740054168534608501950488860496178995492539358968896430359541005270242944361903912845037039934824811769446786359991765864704 (-23607667208988390047271/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_7 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603564018784568313449294065643541230911203290188212979322035424639304993938327208565922704416017384640297488279195495630187566080649904640674420901340889598758292667339892695822171010922086645015629881148540007073443294042912907720807322839191810 (-188846240522574325229367/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_8 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3605458594432241488824773529768900103900000424549467996474849831469326963480295392945625660537743022268399443854521891625405216484379227684601732285912350656408729133452642105870982252051661389002067386814611159628563949517540684383659446694351108 (-23618190745926995078521/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_9 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3604152705480651902520112785846737305230641566772408926441124480910136255572011179183218199705841332337534851815598056581887420479590693474881424976679074551814904288937835680440948772065762487661645276907053395343671188779364798669186615081996544 (-47219272075565402682099/11375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_10 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603932713098229961447776233301103392197239067477335775690361893080836774903588397563106609565549707261366690494667112509811952364943887234841055678218547144305601438416212724067588159681695186593843850506893042773993150729418493935969233891528962 (-188865557622409619383533/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_11 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3604149267285710442376020825738812686105567935285626801369639881994617576852361177855600730446434014496692860198787064976513477549431444488156195024880099721160202097389612039130895664980819715757053164878365436565791297611085248502342976029102336 (-37775381664184780358927/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_12 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3604014474415826588079344734486064453233425336989629651532334884367771578203893898086914916495254033428500609060992116039951020295654821149884823875110755501143936746079072163239115992228895447260024387722475233158661594230983206494379129526325506 (-23608730751124159527729/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_13 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3604304506996726053323854832775065359010625754484594408873392645931127418787276139247804158594340548311268502462199156978514692626458120602713548844469255722849089676387800099586300304894651385739593546314521434969457619107470623861789864992391298 (-37777008997949997983573/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_14 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3605475967735471188572682546418100385189525567783773306957800799050395951039141499395511529512638685749055498064759940326619083747487545093525123503480331370501515052361425893519510961284475458254903316250654040384986387519886592482131036212334855 (-3778928666973257361/910000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_15 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3602878984489314986248347284774313310167857484798828351450689396079583718659169670638358409856179645217786534247792540859055642789422148836000929052446809827366766511906808579811829223521880570385276188286927120588320411840724825252753091099398404 (-188810336679920110555137/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_16 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3603969074614434234972680304930078382100398459551168738143634728178016499121830499435964704724341963841805692803390370459494121794235417685781878857978938072069771379777623977028847093132405142097445070028365557695916394008708658982204339874992388 (-188867466777795581660531/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560572_17 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3601218440520077514078828190216083530052625913882912214982007918747485487924438275939290564121763877334329337624916792119782164617936113660150649305725721735103969885722560872166270860815583237137871785987562764023800950926907104291334015436771458 (-37744663610744355563573/9100000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560572 : ChartTree 128 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560572_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560572_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560572_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560572_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560572_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560572_14)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560572_15)
          (.leaf leaf_relativeHlawka320Band1BoxCap560572_16))
        (.leaf leaf_relativeHlawka320Band1BoxCap560572_17)))

private def supportIndex_relativeHlawka320Band1BoxCap560572 {n : ℕ} (start : ℕ) (h : start+n≤128)
    (j : Fin n) : Fin 128 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560572_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560572.support (supportIndex_relativeHlawka320Band1BoxCap560572 0 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560572_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560572.support (supportIndex_relativeHlawka320Band1BoxCap560572 64 (by decide) j)).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560572 : ∀ j, ((model_relativeHlawka320Band1BoxCap560572.support j).witness).Valid supportGridRelative263d80n128 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560572 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560572_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560572 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560572_through128 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560572_0_valid : leaf_relativeHlawka320Band1BoxCap560572_0.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560572_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_1_valid : leaf_relativeHlawka320Band1BoxCap560572_1.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560572_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_2_valid : leaf_relativeHlawka320Band1BoxCap560572_2.Valid model_relativeHlawka320Band1BoxCap560572 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560572_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_3_valid : leaf_relativeHlawka320Band1BoxCap560572_3.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560572_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_4_valid : leaf_relativeHlawka320Band1BoxCap560572_4.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560572_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_5_valid : leaf_relativeHlawka320Band1BoxCap560572_5.Valid model_relativeHlawka320Band1BoxCap560572 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560572_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_6_valid : leaf_relativeHlawka320Band1BoxCap560572_6.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560572_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_7_valid : leaf_relativeHlawka320Band1BoxCap560572_7.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560572_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_8_valid : leaf_relativeHlawka320Band1BoxCap560572_8.Valid model_relativeHlawka320Band1BoxCap560572 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560572_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_9_valid : leaf_relativeHlawka320Band1BoxCap560572_9.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560572_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_10_valid : leaf_relativeHlawka320Band1BoxCap560572_10.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560572_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_11_valid : leaf_relativeHlawka320Band1BoxCap560572_11.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560572_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_12_valid : leaf_relativeHlawka320Band1BoxCap560572_12.Valid model_relativeHlawka320Band1BoxCap560572 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560572_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_13_valid : leaf_relativeHlawka320Band1BoxCap560572_13.Valid model_relativeHlawka320Band1BoxCap560572 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560572_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_14_valid : leaf_relativeHlawka320Band1BoxCap560572_14.Valid model_relativeHlawka320Band1BoxCap560572 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560572_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_15_valid : leaf_relativeHlawka320Band1BoxCap560572_15.Valid model_relativeHlawka320Band1BoxCap560572 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560572_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_16_valid : leaf_relativeHlawka320Band1BoxCap560572_16.Valid model_relativeHlawka320Band1BoxCap560572 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560572_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560572_17_valid : leaf_relativeHlawka320Band1BoxCap560572_17.Valid model_relativeHlawka320Band1BoxCap560572 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560572) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560572_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560572 : tree_relativeHlawka320Band1BoxCap560572.Valid model_relativeHlawka320Band1BoxCap560572 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560572_0_valid,leaf_relativeHlawka320Band1BoxCap560572_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560572_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560572_3_valid,leaf_relativeHlawka320Band1BoxCap560572_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560572_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560572_6_valid,leaf_relativeHlawka320Band1BoxCap560572_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560572_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560572_9_valid,leaf_relativeHlawka320Band1BoxCap560572_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560572_11_valid,leaf_relativeHlawka320Band1BoxCap560572_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560572_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560572_14_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560572_15_valid,leaf_relativeHlawka320Band1BoxCap560572_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560572_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560572 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560572.orders model_relativeHlawka320Band1BoxCap560572.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560572,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560572.orders model_relativeHlawka320Band1BoxCap560572.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560572.orders model_relativeHlawka320Band1BoxCap560572.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560572.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560570_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560570_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560571_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560572.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560572.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560572,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560572.signs i (model_relativeHlawka320Band1BoxCap560572.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560572 p (105/32 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n128,support_relativeHlawka320Band1BoxCap560572,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560572 valid_relativeHlawka320Band1BoxCap560572
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (105/32 : ℝ)≤p) (hb : p≤(263/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560570 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560571 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560572 p ha hb X h he ht

#print axioms solution
