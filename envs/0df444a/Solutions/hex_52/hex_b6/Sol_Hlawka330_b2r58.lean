-- Prove2me | solution 1 for Hlawka330.b2r58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:31:09.5443+00:00
-- url     : https://prove2.me/submissions/322bab3e-288b-463e-a36b-2b70a86d7df1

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

def gridExponentsRelative1101d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110311245952, 10110311245955), (10220973423424, 10220973423427), (10331984936455, 10331984936458),
  (10443344208488, 10443344208491), (10555049681993, 10555049681996), (10667099818091, 10667099818094), (10779493096192, 10779493096195),
  (10892228013651, 10892228013654), (11005303085415, 11005303085418), (11118716843701, 11118716843704), (11232467837662, 11232467837665),
  (11346554633076, 11346554633079), (11460975812036, 11460975812039), (11575729972653, 11575729972656), (11690815728758, 11690815728761),
  (11806231709622, 11806231709625), (11921976559673, 11921976559676), (12038048938231, 12038048938234), (12154447519237, 12154447519240),
  (12271170991000, 12271170991003), (12388218055940, 12388218055943), (12505587430349, 12505587430352), (12623277844146, 12623277844149),
  (12741288040643, 12741288040646), (12859616776321, 12859616776324), (12978262820601, 12978262820604), (13097224955629, 13097224955632),
  (13216501976064, 13216501976067), (13336092688869, 13336092688872), (13455995913104, 13455995913107), (13576210479736, 13576210479739),
  (13696735231435, 13696735231438), (13817569022393, 13817569022396), (13938710718129, 13938710718132), (14060159195319, 14060159195322),
  (14181913341608, 14181913341611), (14303972055443, 14303972055446), (14426334245900, 14426334245903), (14548998832521, 14548998832524),
  (14671964745147, 14671964745150), (14795230923763, 14795230923766), (14918796318342, 14918796318345), (15042659888689, 15042659888692),
  (15166820604295, 15166820604298), (15291277444193, 15291277444196), (15416029396809, 15416029396812), (15541075459827, 15541075459830),
  (15666414640051, 15666414640054), (15792045953266, 15792045953269), (15917968424115, 15917968424118), (16044181085962, 16044181085965),
  (16170682980769, 16170682980772), (16297473158973, 16297473158976), (16424550679363, 16424550679366), (16551914608961, 16551914608964),
  (16679564022907, 16679564022910), (16807498004342, 16807498004345), (16935715644297, 16935715644300), (17064216041585, 17064216041588),
  (17192998302690, 17192998302693), (17322061541663, 17322061541666), (17451404880017, 17451404880020), (17581027446627, 17581027446630),
  (17710928377627, 17710928377630), (17841106816316, 17841106816319), (17971561913059, 17971561913062), (18102292825192, 18102292825195),
  (18233298716931, 18233298716934), (18364578759282, 18364578759285), (18496132129947, 18496132129950), (18627958013242, 18627958013245),
  (18760055600007, 18760055600010), (18892424087523, 18892424087526), (19025062679428, 19025062679431), (19157970585636, 19157970585639),
  (19291147022258, 19291147022261), (19424591211520, 19424591211523), (19558302381688, 19558302381691), (19692279766993, 19692279766996),
  (19826522607555, 19826522607558), (19961030149306, 19961030149309), (20095801643926, 20095801643929), (20230836348765, 20230836348768),
  (20366133526775, 20366133526778), (20501692446444, 20501692446447), (20637512381725, 20637512381728), (20773592611974, 20773592611977),
  (20909932421881, 20909932421884), (21046531101406, 21046531101409), (21183387945721, 21183387945724), (21320502255141, 21320502255144),
  (21457873335069, 21457873335072), (21595500495931, 21595500495934), (21733383053124, 21733383053127), (21871520326949, 21871520326952),
  (22009911642561, 22009911642564), (22148556329910, 22148556329913), (22287453723686, 22287453723689), (22426603163266, 22426603163269),
  (22566003992658, 22566003992661), (22705655560449, 22705655560452), (22845557219756, 22845557219759), (22985708328171, 22985708328174),
  (23126108247712, 23126108247715), (23266756344776, 23266756344779), (23407651990087, 23407651990090), (23548794558650, 23548794558653),
  (23690183429701, 23690183429704), (23831817986667, 23831817986670), (23973697617111, 23973697617114), (24115821712695, 24115821712698),
  (24258189669131, 24258189669134), (24400800886139, 24400800886142), (24543654767402, 24543654767405), (24686750720528, 24686750720531),
  (24830088157003, 24830088157006), (24973666492151, 24973666492154), (25117485145097, 25117485145100), (25261543538721, 25261543538724),
  (25405841099625, 25405841099628), (25550377258089, 25550377258092), (25695151448034, 25695151448037), (25840163106987, 25840163106990),
  (25985411676040, 25985411676043), (26130896599816, 26130896599819), (26276617326431, 26276617326434), (26422573307459, 26422573307462),
  (26568763997898, 26568763997901)
]

def supportGridRelative1101d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1101d320n128[i.val]!⟩

theorem supportGridValidRelative1101d320n128 : supportGridRelative1101d320n128.Valid (1101/781:ℚ) (1101/781:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2199/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1117615681603/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1532488782343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6117615681603/5000000000000 : ℝ) ^ (2199/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6117615681603/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2199/640:ℚ)) ⟨6117615681603, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13767720145549/10000000000000 : ℝ) ^ (2199/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13767720145549/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2199/640:ℚ)) ⟨13767720145549, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2199/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(155615499/124610000:ℚ),(26520620379/12461000000:ℚ),(361943/500000:ℚ),(1117615681603/5000000000000:ℚ),(1532488782343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0580_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000011/2500000000000:ℚ),(91819/50000000:ℚ),(91819/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_0_valid : cap_relativeHlawka330Band2Box0580_0.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_0) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000011/2500000000000:ℚ),(16973/50000000:ℚ),(91819/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_1_valid : cap_relativeHlawka330Band2Box0580_1.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_1) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499532212511/2500000000000:ℚ),(33333/10000000:ℚ),(183629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_2_valid : cap_relativeHlawka330Band2Box0580_2.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_2) (p:=(2199/640:ℚ)) (caps:=![⟨(9112321/125000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000011/2500000000000:ℚ),(91819/50000000:ℚ),(16973/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_3_valid : cap_relativeHlawka330Band2Box0580_3.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_3) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9112321/125000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(9112321/125000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_4 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499532212511/2500000000000:ℚ),(4243/12500000:ℚ),(33333/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_4_valid : cap_relativeHlawka330Band2Box0580_4.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_4) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9112321/125000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(9112321/125000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996257897231/10000000000000:ℚ),(333313/100000000:ℚ),(333313/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_5_valid : cap_relativeHlawka330Band2Box0580_5.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_5) (p:=(2199/640:ℚ)) (caps:=![⟨(9112321/125000000000:ℚ),(9112321/125000000000:ℚ)⟩,⟨(9112321/125000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(9112321/125000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247477061569/1250000000000:ℚ),(1798319/100000000:ℚ),(36707/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_6_valid : cap_relativeHlawka330Band2Box0580_6.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_6) (p:=(2199/640:ℚ)) (caps:=![⟨(7889314113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247477061569/1250000000000:ℚ),(36707/20000000:ℚ),(1798319/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_7_valid : cap_relativeHlawka330Band2Box0580_7.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_7) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010391/10000000000000:ℚ),(495489/50000000:ℚ),(91819/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_8_valid : cap_relativeHlawka330Band2Box0580_8.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_8) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247477060943/1250000000000:ℚ),(1798319/100000000:ℚ),(990427/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_9_valid : cap_relativeHlawka330Band2Box0580_9.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_9) (p:=(2199/640:ℚ)) (caps:=![⟨(7889314113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7889314113/10000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010391/10000000000000:ℚ),(495489/50000000:ℚ),(495489/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_10_valid : cap_relativeHlawka330Band2Box0580_10.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_10) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0580_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247477060943/1250000000000:ℚ),(990427/100000000:ℚ),(1798319/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0580_11_valid : cap_relativeHlawka330Band2Box0580_11.Valid (2199/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0580_11) (p:=(2199/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(7889314113/10000000000000:ℚ)⟩,⟨(42690329109/5000000000000:ℚ),(42690329109/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0580 : ChartReplay 128 105 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1101d320n128 (by decide) (1101/781:ℚ) 553726603321673373852604168805691989284542453310404693827699877778607921869018220172145120852949615236648889504281535732922318036417544726590323077202828165074772831788564425183437327564633816782915751188211840232013890553556549501272058268437380001326563819171833904409545529703461423870517060865014853520217352526579510892340888472023442339189756713792750216361762834789106443981524523799807632881160041139755364670834453868561907546472035280368177628103959342701139009314881873011545909902436543929668250518174345092973730310903085648790253261603861578856657153668560629722466399124367653457429890749099577193341837786611607996047009228457935855081443437223849402107692480832742309348835649871199740216525392656533488633338789456149459658834609970718412039943521133825019093686062596675474811859339612341503275104519753886898578781735059125853896875147537512649936451631092750510078550635081518786249791216286489341050229774745356258930906251493479696580509993276530758824552885198910988845625993135031047640019235062868076476091969577554024833232751685984218692799684281512771225173290636697660739847236084899070543526738951631518406615169984128256718388170254366011851416227029928041203000398299204502735584519884904947721731734989187424326056679170461013326846924568490290187496907340674228437329118334423153074448664427254711003968729897191279586682299301171032974728415443675355547464588127619687005012386685008086492791489569191407228144524096529866811184775808271167727131775850000193258206192881554505549483641574830138370322768569237805450688636540200074988531498023521054557470679935029376361647421690455185622017472375459499460574992579294416063534880559902338078053286470664249367987363474311568126845156784450958556778109900622772694491831760197274958785860169833757358950187607355382935629368992636642121244238637964293132415586650886713507452364119228883704300527286430500825287394311724007222271165109610247073014096693487573498906995774724763289025462358912496212428835010127013243378587746648395910250090547020782072801746971992559706607698677545990435699720661587669266663253911129027601536329133146757824104635309552362879346009176235895440328438165334008975138846344379912439616915198464569377544923153521417345822384876716599737859692451155388293465851579050764342726685814101651347010663704495976227680261041329919443312582222364380532000423936551906540006585997042018218515749005778708682757235523227775019763038155837866618198605873989007316875993229820340136272006310916371807220185075547647574281671507429901407505126703466483631993458648891051711021290546224972272468679222989870793452488403196867773995009804607752912720370490362919448953014755137788786027488170130391387920970569236477 j.val
  caps := ![cap_relativeHlawka330Band2Box0580_0,cap_relativeHlawka330Band2Box0580_1,cap_relativeHlawka330Band2Box0580_2,cap_relativeHlawka330Band2Box0580_3,cap_relativeHlawka330Band2Box0580_4,cap_relativeHlawka330Band2Box0580_5,cap_relativeHlawka330Band2Box0580_6,cap_relativeHlawka330Band2Box0580_7,cap_relativeHlawka330Band2Box0580_8,cap_relativeHlawka330Band2Box0580_9,cap_relativeHlawka330Band2Box0580_10,cap_relativeHlawka330Band2Box0580_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0580_0 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900209290434095965186937245883358809795890599331611771668897133275517639615800077631090980235480160668009004228772341055315217758966987596377196435421937835167908103636794567353834998540063181339866336219843666676403529171983678300997901860925696 (-3498529350207655491067647/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_1 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3899990183647339878606164060394164146245458005238394394484933423818494316913172374938380111973494297945489780029568291741049115306322222164990092684253343119780524027529453024870813035606264436414347166210216894860006032394685573359163824539103488 (-3498332856909815472386397/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_2 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900644821173674035365020004721281661071507233242330028192080416669752157919281227795017361195482200707748621920614886094453385278810610315352326502386702859636230358903447786325197557395788427126263450097158366062605691340855969621500308310528131 (-3498919992211059544173897/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_3 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900207935993664112601376837264933161269879729669971955522855461464755811049243567964190919990539257435875899936047865347167860235525880195346148656279432061060498398810739106589449536561151224222275514933731498467038831933034234818743774511652993 (-3498528137230530010248897/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_4 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900851008682466038661388680733025384973802701231791647892064019191195124275689639671766113912521560072648830802907661634003916472862855070429947518229731733117330483869688429792179707696311189060525557056506282269912804981774816759077581416231173 (-27992839925578922680974513/6230500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_5 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900807901011034610562939198992631650259407701774521502940383697272422231537045175354309929362978544514900442563138668345767794618277392596475294219468353059755904383641807670164466888919549551195142007318160182486397661542072798016353919257997568 (-6998132632298505428613603/1557625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_6 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900780134982185537139550560546809157964740835660269496320333482284441964746282473640536488349403521303501073286337171307417910796586861532741559002312557358761210190150771171188498977137552007590188252111480541796115039046995982499269700363940096 (-1749520694847981883188567/389406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_7 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900662038195315300029574115815326083186129329726141619356212718223250810529637100489932619776453261037253612434925334257162361918733544646248227947360939906716428044861865432528249555731938712724334008891463108129272430330433120641233832083124480 (-6997871115332511450748449/1557625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_8 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900839626173453719810108458409951348445065469324265623307793726721672809327021783642461183546481383239817950187535705312532758466764624228062291073946073010969495429563710225737955559203438718170022174489158248477725149986578454331170091610599554 (-27992758229523001636828761/6230500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_9 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900738043141077780769645761254109102381616161741476293645017204015161437508589682231310726616133663619992963838141353012024555578999793546171486819493763113783681194323260996276001966025823991921872798250283000397630887090851872390388477425442944 (-6998007328740447645086397/1557625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_10 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900459601444642101852573121751728328623953782812694770929224004997285732845280926035853740766650956781626547286151470556645834925372867421558970210124859629298547163191885054817121793137933623215763888253647802990823448622908781353182690482102400 (-1399501553086098507248889/311525000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_11 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900265161101902110207170683643643798722662056214035622520942317279527810866393120692688752021368444054087638741744832770349750881278575033399010602743432175291954459839010424756354120739731019139989827277753249843605859381239935145358197803229312 (-1749289734475692275342637/389406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_12 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900243255632612874199286136340285875576000268154044182250813268770806522185915975553572557272049935450325977494274011503960107370798145776713813410834714507198009289685074436836074712116499694962525583642186713837520995755520954891553272792948864 (-3498559854835574207180463/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_13 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3899926420759325467273153337100418078996000705473099050939500574006030803016301587225106271975008181454297779466783257267193920805851478320835636208712310199865782438423342133995464446644182122863740888936743861069058523529824755072705411217289482 (-3498275649634230045826011/778812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0580_14 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3900829259494765046158389470627393307024089992697901035965387616237766985818749014228043067571461144665761637170994723902734311442963225036237465618409662561079079868684699091055970994514356627003074533571296443894359396897189206283380281265549578 (-13996341988943453693195343/3115250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0580 : ChartTree 105 12 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0580_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0580_1)
                  (.split 0 true
                    (.leaf leaf_relativeHlawka330Band2Box0580_2)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band2Box0580_3)
                      (.leaf leaf_relativeHlawka330Band2Box0580_4)))))
              (.leaf leaf_relativeHlawka330Band2Box0580_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band2Box0580_6)
              (.leaf leaf_relativeHlawka330Band2Box0580_7)))
          (.leaf leaf_relativeHlawka330Band2Box0580_8))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0580_9)
            (.leaf leaf_relativeHlawka330Band2Box0580_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0580_11)
            (.leaf leaf_relativeHlawka330Band2Box0580_12))))
      (.leaf leaf_relativeHlawka330Band2Box0580_13))
    (.leaf leaf_relativeHlawka330Band2Box0580_14)

private def supportIndex_relativeHlawka330Band2Box0580 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0580_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0580.support (supportIndex_relativeHlawka330Band2Box0580 0 (by decide) j)).witness).Valid supportGridRelative1101d320n128 (1101/781:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0580_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band2Box0580.support (supportIndex_relativeHlawka330Band2Box0580 64 (by decide) j)).witness).Valid supportGridRelative1101d320n128 (1101/781:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0580 : ∀ j, ((model_relativeHlawka330Band2Box0580.support j).witness).Valid supportGridRelative1101d320n128 (1101/781:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0580 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0580_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0580 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0580_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0580_0_valid : leaf_relativeHlawka330Band2Box0580_0.Valid model_relativeHlawka330Band2Box0580 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0580_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_1_valid : leaf_relativeHlawka330Band2Box0580_1.Valid model_relativeHlawka330Band2Box0580 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0580_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_2_valid : leaf_relativeHlawka330Band2Box0580_2.Valid model_relativeHlawka330Band2Box0580 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0580_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_3_valid : leaf_relativeHlawka330Band2Box0580_3.Valid model_relativeHlawka330Band2Box0580 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0580_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_4_valid : leaf_relativeHlawka330Band2Box0580_4.Valid model_relativeHlawka330Band2Box0580 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0580_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_5_valid : leaf_relativeHlawka330Band2Box0580_5.Valid model_relativeHlawka330Band2Box0580 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0580_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_6_valid : leaf_relativeHlawka330Band2Box0580_6.Valid model_relativeHlawka330Band2Box0580 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0580_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_7_valid : leaf_relativeHlawka330Band2Box0580_7.Valid model_relativeHlawka330Band2Box0580 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0580_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_8_valid : leaf_relativeHlawka330Band2Box0580_8.Valid model_relativeHlawka330Band2Box0580 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0580_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_9_valid : leaf_relativeHlawka330Band2Box0580_9.Valid model_relativeHlawka330Band2Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0580_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_10_valid : leaf_relativeHlawka330Band2Box0580_10.Valid model_relativeHlawka330Band2Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0580_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_11_valid : leaf_relativeHlawka330Band2Box0580_11.Valid model_relativeHlawka330Band2Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0580_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_12_valid : leaf_relativeHlawka330Band2Box0580_12.Valid model_relativeHlawka330Band2Box0580 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0580_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_13_valid : leaf_relativeHlawka330Band2Box0580_13.Valid model_relativeHlawka330Band2Box0580 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0580_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0580_14_valid : leaf_relativeHlawka330Band2Box0580_14.Valid model_relativeHlawka330Band2Box0580 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0580) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0580_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0580 : tree_relativeHlawka330Band2Box0580.Valid model_relativeHlawka330Band2Box0580 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0580_0_valid,⟨leaf_relativeHlawka330Band2Box0580_1_valid,⟨leaf_relativeHlawka330Band2Box0580_2_valid,⟨leaf_relativeHlawka330Band2Box0580_3_valid,leaf_relativeHlawka330Band2Box0580_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0580_5_valid⟩,⟨leaf_relativeHlawka330Band2Box0580_6_valid,leaf_relativeHlawka330Band2Box0580_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0580_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0580_9_valid,leaf_relativeHlawka330Band2Box0580_10_valid⟩,⟨leaf_relativeHlawka330Band2Box0580_11_valid,leaf_relativeHlawka330Band2Box0580_12_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0580_13_valid⟩,leaf_relativeHlawka330Band2Box0580_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0580 (p : ℝ) (hpa : (2199/640 : ℝ)≤p) (hpb : p≤(1101/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (155615499/124610000 : ℝ) (26520620379/12461000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0580.orders model_relativeHlawka330Band2Box0580.signs := by
    simpa only [model_relativeHlawka330Band2Box0580,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0580.orders model_relativeHlawka330Band2Box0580.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0580.orders model_relativeHlawka330Band2Box0580.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0580.caps j).Valid (2199/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0580_0_valid
    · exact cap_relativeHlawka330Band2Box0580_1_valid
    · exact cap_relativeHlawka330Band2Box0580_2_valid
    · exact cap_relativeHlawka330Band2Box0580_3_valid
    · exact cap_relativeHlawka330Band2Box0580_4_valid
    · exact cap_relativeHlawka330Band2Box0580_5_valid
    · exact cap_relativeHlawka330Band2Box0580_6_valid
    · exact cap_relativeHlawka330Band2Box0580_7_valid
    · exact cap_relativeHlawka330Band2Box0580_8_valid
    · exact cap_relativeHlawka330Band2Box0580_9_valid
    · exact cap_relativeHlawka330Band2Box0580_10_valid
    · exact cap_relativeHlawka330Band2Box0580_11_valid
  have hExtra : model_relativeHlawka330Band2Box0580.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0580.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0580,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0580.signs i (model_relativeHlawka330Band2Box0580.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0580 p (2199/640 : ℝ) (1101/320:ℚ) (1101/781:ℚ) supportGridRelative1101d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1101d320n128,support_relativeHlawka330Band2Box0580,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0580 valid_relativeHlawka330Band2Box0580
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2199/640 : ℝ)≤p) (hb : p≤(1101/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (155615499/124610000 : ℝ) (26520620379/12461000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0580 p ha hb X h he ht

#print axioms solution
