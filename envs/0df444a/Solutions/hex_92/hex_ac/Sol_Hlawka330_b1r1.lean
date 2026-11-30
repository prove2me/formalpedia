-- Prove2me | solution 1 for Hlawka330.b1r1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:19:16.139131+00:00
-- url     : https://prove2.me/submissions/7bc2ef44-ff39-4943-8768-db3cdba6d1b8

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
private def cap_relativeHlawka330Band1Box0010_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002507/10000000000000:ℚ),(44183/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_0_valid : cap_relativeHlawka330Band1Box0010_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_1_valid : cap_relativeHlawka330Band1Box0010_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997737408757/10000000000000:ℚ),(203099/50000000:ℚ),(28147/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_2_valid : cap_relativeHlawka330Band1Box0010_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_2) (p:=(67/20:ℚ)) (caps:=![⟨(37004799/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997737408757/10000000000000:ℚ),(203099/50000000:ℚ),(44181/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_3_valid : cap_relativeHlawka330Band1Box0010_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_3) (p:=(67/20:ℚ)) (caps:=![⟨(37004799/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997737569411/5000000000000:ℚ),(406171/100000000:ℚ),(406171/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_4_valid : cap_relativeHlawka330Band1Box0010_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_4) (p:=(67/20:ℚ)) (caps:=![⟨(37004799/400000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(37004799/400000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_5_valid : cap_relativeHlawka330Band1Box0010_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_6_valid : cap_relativeHlawka330Band1Box0010_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_7_valid : cap_relativeHlawka330Band1Box0010_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_7) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0010_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0010_8_valid : cap_relativeHlawka330Band1Box0010_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0010_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0010 : ChartReplay 64 63 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n64 (by decide) (537/377:ℚ) 24860017819985551388675308122758165428054870525176679508178881333677414103892276597797508568909749027912343519483822875601680068402263770393991245382003354891617861799067765920633972030116922314206368132167431384161551987332128829773515373336997203645970268370422247771805819435454331637741382229833426547410678591986523245053552347847531911586337043441626521431718401948693213986847125809783076364150466513949402930357546250435027370321165551622863282491324276947855554079559897747097806875719469900529809033196755598922976866541141453644015378728409135992200746513565423918646702636847505773120359414228515463243008814741836380030887391235016239341546510234198448834220727254247391915601066594783480555477888618267002272866667791386799672928158788688167943567384547361366633589146040446161486081361299714278124989155664295612401431057608755071059045803152038299529968127771694154966141784324645555948406396583938817839395249323674479753767270369226264762335189674409056368312764999370172555131216454201053839543826876548208990482801734247080627664729648273479680479848791897404683890054247118713056121645844034671353454498406694495549976332214327792702848491935966992958434368933086853726694330340885292623996964987538973708363440871966879983283444123717469542963957203167147104271744035318373723486536134002916169363125355121778899916218012308331276429170129209284863359518972062385344493502687221076231884304544017967623421820220344435044769670015654706666455354429442518107953402244504088685694975007677408524040119268652941162438196091995349129064973065644130672054186899798960947958103468525328327868978098339113131794848848 j.val
  caps := ![cap_relativeHlawka330Band1Box0010_0,cap_relativeHlawka330Band1Box0010_1,cap_relativeHlawka330Band1Box0010_2,cap_relativeHlawka330Band1Box0010_3,cap_relativeHlawka330Band1Box0010_4,cap_relativeHlawka330Band1Box0010_5,cap_relativeHlawka330Band1Box0010_6,cap_relativeHlawka330Band1Box0010_7,cap_relativeHlawka330Band1Box0010_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0010_0 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737039174409543817092402005710915606582237375444389985140041783598558468752208379096905332477750590278913634423615309495210416148954277613147623995462199992361034066728509069263757901167409712519150015964593391584038531167478271109831870380376193 (-269012441346232899/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_1 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737374684932630289256862348842476980248258417882371752859080937225367509741248841626761028913256551046815562617281988617895173447452629931051785887793221145528045798027165628840456511705813798345065959739798474908364083794269325127901266039013634 (-1076146365944982609/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_2 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737297169264847488743734309645802802882514340656950411164647071727496175750690566318387143577125205365714492844946687740502540101901584711896824872350787455495000524085824111878167615889591240198557876626575764934254096403921922041910610243354882 (-269031012543150903/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_3 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3736862940871837797344203472175504233918906185894798884535257963746530788031150562135142009689832981842992770230635310980564909330943326141162611599965114066815230003834121851738714804297816469693081734398883824457161291950803537017937720936444035 (-1075999022812940763/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_4 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737316522134862113355984841400647068443716722844628357762555572719363739343845710181425661965599985808858706930561785600636500209946643438757478990808515807582798161749537562223483852944845411134360348904234689594412505401056617872221181596664068 (-269032411404126813/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_5 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3733424355225913355063768252645617255406043786073119072781180709865202420958190500859324519130421492164281131205499738075303477164912083234765061535983432527416774773936826217748507820955036853062171234071129971802895877107226921179286355415924993 (-1075008922258432887/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_6 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3732780969973934905997651251618964193310438265190299329578141926869066926956792794338573688946978041077378597570924387064429076727072522755976589828610763370831966204988644064077842910973905811109028661415277565254178162645046361454730182572638465 (-537411830831270847/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_7 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3736202312551286311160770068469109123399900583896683897909886925811677256600446456391654300440390426508075776456066520646336662157076956888685878108282856783386322596344416062670789168398815587800441698865226543623969164898385948901171441727811714 (-21516175859359323/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_8 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737078713651376805917336351795114634300941580568898166160471788730663913342439336889905063343928526672069886853812941721062300178196098634711815442467900431514291838770915222314130586640213721063215149999240724360285187945876061050383786274455814 (-538030577143266213/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_9 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737077020600837193856193179948930953380645127024510545362100642469566462138756013647802470668690819608150528013030554806608524814903942525739843446096909459420082972513290166108112432943529972755633801176880833501199608113316622292218784908837126 (-1076060665346808627/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_10 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3737020212243500728107694288634574097260877861610632069217225199992054230490544771645824332999661485579030612723707544571551079795055659803023135366241550800312747616800468673696640418876820034164121258684813754408280830292533133892224466903593088 (-1076044306694939343/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_11 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3731021291383870486268976930544715513594408594805018178681083476403457823333969572685408187453873149202749292010711185131450068262018666081869322134106611649052941168814565064153059183027220552382738435227457831969530959880232906972536322383306880 (-268579241710575723/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_12 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3733017215641536873915048670579358245977150336596610441599861843453247364374765075402341192603233584378654433497924855997030957970435935310074223016025677375825207078176928840400301334931398722054712373537108952950835235482701629264712684106743936 (-1074891678441737181/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_13 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3733680318420569020058035278773565961431448977980154118726582197220069079707893767460487834324183292572275374740972571342991321380179322413080213742357376754179958081183996323530192189458071309650208952311597499605907202496894200780910480786067584 (-537541310799984207/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0010_14 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3735854429735796060492469420642864368613633510965764704164963897295063057281525756369700591283030424816719848804984408752458639789390563985606744072405379101368935605305527610222051723197856142191061812691499947956703501726182497058091762309652608 (-1075708624216295451/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0010 : ChartTree 63 9 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0010_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0010_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0010_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0010_3)
                      (.leaf leaf_relativeHlawka330Band1Box0010_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0010_5))
            (.leaf leaf_relativeHlawka330Band1Box0010_6))
          (.leaf leaf_relativeHlawka330Band1Box0010_7))
        (.leaf leaf_relativeHlawka330Band1Box0010_8))
      (.leaf leaf_relativeHlawka330Band1Box0010_9))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0010_10)
            (.leaf leaf_relativeHlawka330Band1Box0010_11))
          (.leaf leaf_relativeHlawka330Band1Box0010_12))
        (.leaf leaf_relativeHlawka330Band1Box0010_13))
      (.leaf leaf_relativeHlawka330Band1Box0010_14))

private theorem support_relativeHlawka330Band1Box0010 : ∀ j, ((model_relativeHlawka330Band1Box0010.support j).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0010_0_valid : leaf_relativeHlawka330Band1Box0010_0.Valid model_relativeHlawka330Band1Box0010 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0010_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_1_valid : leaf_relativeHlawka330Band1Box0010_1.Valid model_relativeHlawka330Band1Box0010 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0010_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_2_valid : leaf_relativeHlawka330Band1Box0010_2.Valid model_relativeHlawka330Band1Box0010 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0010_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_3_valid : leaf_relativeHlawka330Band1Box0010_3.Valid model_relativeHlawka330Band1Box0010 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0010_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_4_valid : leaf_relativeHlawka330Band1Box0010_4.Valid model_relativeHlawka330Band1Box0010 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0010_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_5_valid : leaf_relativeHlawka330Band1Box0010_5.Valid model_relativeHlawka330Band1Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0010_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_6_valid : leaf_relativeHlawka330Band1Box0010_6.Valid model_relativeHlawka330Band1Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0010_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_7_valid : leaf_relativeHlawka330Band1Box0010_7.Valid model_relativeHlawka330Band1Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0010_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_8_valid : leaf_relativeHlawka330Band1Box0010_8.Valid model_relativeHlawka330Band1Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0010_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_9_valid : leaf_relativeHlawka330Band1Box0010_9.Valid model_relativeHlawka330Band1Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0010_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_10_valid : leaf_relativeHlawka330Band1Box0010_10.Valid model_relativeHlawka330Band1Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0010_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_11_valid : leaf_relativeHlawka330Band1Box0010_11.Valid model_relativeHlawka330Band1Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0010_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_12_valid : leaf_relativeHlawka330Band1Box0010_12.Valid model_relativeHlawka330Band1Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0010_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_13_valid : leaf_relativeHlawka330Band1Box0010_13.Valid model_relativeHlawka330Band1Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0010_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0010_14_valid : leaf_relativeHlawka330Band1Box0010_14.Valid model_relativeHlawka330Band1Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0010_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0010 : tree_relativeHlawka330Band1Box0010.Valid model_relativeHlawka330Band1Box0010 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0010_0_valid,⟨leaf_relativeHlawka330Band1Box0010_1_valid,⟨leaf_relativeHlawka330Band1Box0010_2_valid,⟨leaf_relativeHlawka330Band1Box0010_3_valid,leaf_relativeHlawka330Band1Box0010_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0010_5_valid⟩,leaf_relativeHlawka330Band1Box0010_6_valid⟩,leaf_relativeHlawka330Band1Box0010_7_valid⟩,leaf_relativeHlawka330Band1Box0010_8_valid⟩,leaf_relativeHlawka330Band1Box0010_9_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0010_10_valid,leaf_relativeHlawka330Band1Box0010_11_valid⟩,leaf_relativeHlawka330Band1Box0010_12_valid⟩,leaf_relativeHlawka330Band1Box0010_13_valid⟩,leaf_relativeHlawka330Band1Box0010_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0010 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0010.orders model_relativeHlawka330Band1Box0010.signs := by
    simpa only [model_relativeHlawka330Band1Box0010,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0010.orders model_relativeHlawka330Band1Box0010.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0010.orders model_relativeHlawka330Band1Box0010.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0010.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0010_0_valid
    · exact cap_relativeHlawka330Band1Box0010_1_valid
    · exact cap_relativeHlawka330Band1Box0010_2_valid
    · exact cap_relativeHlawka330Band1Box0010_3_valid
    · exact cap_relativeHlawka330Band1Box0010_4_valid
    · exact cap_relativeHlawka330Band1Box0010_5_valid
    · exact cap_relativeHlawka330Band1Box0010_6_valid
    · exact cap_relativeHlawka330Band1Box0010_7_valid
    · exact cap_relativeHlawka330Band1Box0010_8_valid
  have hExtra : model_relativeHlawka330Band1Box0010.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0010.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0010,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0010.signs i (model_relativeHlawka330Band1Box0010.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0010 p (67/20 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n64,support_relativeHlawka330Band1Box0010,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0010 valid_relativeHlawka330Band1Box0010
private def cap_relativeHlawka330Band1Box0011_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0011_1_valid : cap_relativeHlawka330Band1Box0011_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0011_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0011_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0011_2_valid : cap_relativeHlawka330Band1Box0011_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0011_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0011_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0011_3_valid : cap_relativeHlawka330Band1Box0011_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0011_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0011_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0011_5_valid : cap_relativeHlawka330Band1Box0011_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0011_5) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0011 : ChartReplay 64 121 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n64 (by decide) (537/377:ℚ) 953181961226855147241045557120873065277380094163091612532251844353685321499650507513417007692748119436007627131210701904200150083083642759743037500754436020869086329359706227699704646659707925124723603091006319017844084068759824285344544848350246353613211646683860365182439209875872379478930212171873312600002668648326794078260423089963629103921305199074937048203246387355603903658137617987111325675962119761832630581475594880557673390045523971980023001886616777227508144598535932070262503763336051211715273386167155046040994867316287512777167288620391229971606924563682336304449856309984674465786753455116199823331817433049374102974231918905459879334115355611480805624170334460033806333039377311641870505181897874230639872828631632936003477657902904127814755465279331384778115121209201233494739461983781385928291712132279636975960905884116497808810650408878984665876401605333315439372188147949453488916002471092162523381510131431523949435986130791241294669754653633886990789393802760361543620488189410839778244178939767366283407993712656206102868811103492345382797789762122741051544192142678439983705887299316857426798190019899098114998873896583856848278020539821325463354568570978287605354481921913859954403905338221151842582562467345199466653246834313476966772948622740362618863370439847094112093660413849745205225357466144750141881205234532714206900251504026287742616970401825296733058052642602615317883903134565416637025226180106924867574742594461556536227457904044811692353841126535937642809650778409917929247254803519861814480389507412213034577222506299691780040946372173488366734393957544783256943137585408341513994463497662390048078390324230980299931195321593829592554247222485962846157761261561261931304929723733883023941933575185558327334235586239621041005830122930364099033237284073124359244262443548706528915828153286633165000994108537699669184146689090437952628551907019918250111770684759363759650671047238186108268501316938468600668048717822535980163798706527709240331786587855267549347202404911752160326593124407901175102870820132966690422217358480957060038310520002183897584972005712029573377301645399442011059082235914240994875614309305680131211087748735698884186050843007138173365564998275808251374999484533410810658686137593683108425575652099877793055777405041670633136361856840666199727590044235061918145904179298464997455667842416821726788560093979444657807795304102450439362923009479900116192509120427453274422207120645453654566704658845361012489813170778633160011754446953167253678906448791944644392398152425938375193348547342482341502103988717685902748440029497063861161554440156645922163990667343373597643740259036492553503831647291074853314467054211252855449347247115555247585829480653626384656475395097332502009205917602766415867884768623133328191635578946871878653246566613091536692221494203469009053132582170062521964436513517583185758502913379315560230066301066726345511319123454626929005358425329358291340910461931982003410306519917198666192453469180314104162417178615309423098069532543481444881383378042988584740417193234588224110597501971073826635182438616911469379125990101648419480819351944473011 j.val
  caps := ![cap_relativeHlawka330Band1Box0010_1,cap_relativeHlawka330Band1Box0011_1,cap_relativeHlawka330Band1Box0011_2,cap_relativeHlawka330Band1Box0011_3,cap_relativeHlawka330Band1Box0010_5,cap_relativeHlawka330Band1Box0011_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0011_0 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736766436991080963154233533215884711872244875111424912850818741168530073124036929657583360361257405535318585861632512648440657983255145537753869157527179129589986763258154137215216497500630925130313380257133975630577733052818092583458602228760705 (-1075971245535372141/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_1 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736892295763501467643940769522503449762443369477807224038201743062506769510534613743791254611863532726217610263139092783937471901439359700930112094091561385208418349563356813400372485761677073762540574644684069043419353464228370329865636776808577 (-538003736610354117/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_2 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736085153453945884460459447571805982423105890447396881267781761092319192017712314437688331007646349102450627231456843103802637004059013720018169296359364664420435102689289437739116610331655064752290419405460406599802272924425013638015587514319106 (-215155014975298263/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_3 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3735615761703575564693183351022380950178895217175130676158865307902958898215310588978289791381299662760374226224438202375366607267962526923073439624517168531198033161364377628878845275663816936523546919206719272929403173262807187930743807320523010 (-53781995125023543/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_4 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736576346485880889835677196864365657130737895662093814092045133127408575610290849962570343514630866044517193917682490111740576195367300902680024057708715363659749002412188916437913212909224985142431127252237831840448741919650512744284939681792258 (-1075916496760843959/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_5 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736199733905079881264852598206150339820397026063818145106343097814330884097133339141837226726966479128541153296809094432572873964243942858679468875587956905087768125527639766263444072739716223032832306516386563267791874124592058518071984295248130 (-1075808053771965681/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_6 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3731964502862945798924706266180349605511750946904391471782739218712025522828586946109812835474552372117682051453441668338002963624551262746677219504410837913975561764303450823226918957984129098990569375010537644693925474199733713562915660221645057 (-537294280282529781/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_7 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3737382264589660633842747117779721887300099378642083682118722044911511947487417433095512520955284158786060298847856348879165828663407183530859355168622502295858329906827986406549755167110644883926385365956485258622690394637060547618515844065657089 (-1076148565243926087/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_8 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3729855613063890690922776999910733797294100869621983863614664179763532676711837500438616926741612736716535948252360461901609816865118153114912643542995728250676732690517749361730021612080423174827814193955663939262159268996288457305748333593907331 (-10739813144821779/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_9 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736608879103172829983992715326723144544356999326771778380177837431067308165955024826224432699079757425662178849683724270307365613461884416784897226814564503538943963592498808730013964810665799425538511280625308203134140771046390492889610538504321 (-2689814718728529/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_10 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3736720412063335089799997849561276386387901582308732026516661258875379603614649954756050349992788209386058888801882387792330349430661897828499995526807999286596445514810316741533107963959736562707781427174777219199097689965939943922002147112472705 (-1075957968401115807/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_11 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3737293861304562346109620659516302839824164504982171860447917196300112659929656968180360030833783822942123735656851223818852302255027807493329906074146101615236784255065779939471648514247319783522690553445642986644292901679971910900339786614816898 (-538061556227580387/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_12 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3735958956071417588956460322264834314876640219019048012088374730045918007807099054513242934195444238559208075331647504160405628718451194192950252206833952049178511536527396232228365244196708268931620120892645685983361034904428300882035267333570690 (-537869369492125347/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_13 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3735922229898174015687216985525502343690843413406034221477034747149347790983870648849720726009510438118917949617983135769456234754407576448776786458343485364830315864327182805347617212182462093422614808349857456733671155587801618087452148624785669 (-1075728137663608851/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_14 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3732402221544760411386292854606612303101828168896576758831785692800229273835166430062727727615796807249917564423723318086878078514773459502836852813901296329795111067770602837994167227689394786994449890092954989008290516811209625440227140666130691 (-1074714602953626453/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_15 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3737270184643939697698247327375811534767061139072689258289094811687033571144074443449386605479367957009670895020630182393042116118386750030070170354129798492619836086964497255463656347583509308221750603527578207163238736377389841081055401558409475 (-269029075195241541/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0011_16 : ReplayLeaf 121 6 := (decodeReplayLeaf 16 3730690599543089644836703897021526259047302925824054892952334751715888305060967468176175490272902265527662130503944119574672139323990314187183501248144164680301271464905176527100518855524276004548740207366216453964537858536400840316222602576658691 (-1074221774314349367/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0011 : ChartTree 121 6 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0011_0)
            (.leaf leaf_relativeHlawka330Band1Box0011_1))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0011_2)
              (.leaf leaf_relativeHlawka330Band1Box0011_3))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0011_4)
              (.leaf leaf_relativeHlawka330Band1Box0011_5))))
        (.leaf leaf_relativeHlawka330Band1Box0011_6))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band1Box0011_7)
        (.leaf leaf_relativeHlawka330Band1Box0011_8)))
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0011_9)
            (.leaf leaf_relativeHlawka330Band1Box0011_10))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0011_11)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0011_12)
              (.leaf leaf_relativeHlawka330Band1Box0011_13))))
        (.leaf leaf_relativeHlawka330Band1Box0011_14))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band1Box0011_15)
        (.leaf leaf_relativeHlawka330Band1Box0011_16)))

private def supportIndex_relativeHlawka330Band1Box0011 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0011_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0011.support (supportIndex_relativeHlawka330Band1Box0011 0 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0011_through121 : ∀ j : Fin 57, ((model_relativeHlawka330Band1Box0011.support (supportIndex_relativeHlawka330Band1Box0011 64 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0011 : ∀ j, ((model_relativeHlawka330Band1Box0011.support j).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0011 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0011_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0011 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0011_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0011_0_valid : leaf_relativeHlawka330Band1Box0011_0.Valid model_relativeHlawka330Band1Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0011_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_1_valid : leaf_relativeHlawka330Band1Box0011_1.Valid model_relativeHlawka330Band1Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0011_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_2_valid : leaf_relativeHlawka330Band1Box0011_2.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0011_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_3_valid : leaf_relativeHlawka330Band1Box0011_3.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0011_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_4_valid : leaf_relativeHlawka330Band1Box0011_4.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0011_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_5_valid : leaf_relativeHlawka330Band1Box0011_5.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0011_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_6_valid : leaf_relativeHlawka330Band1Box0011_6.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0011_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_7_valid : leaf_relativeHlawka330Band1Box0011_7.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0011_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_8_valid : leaf_relativeHlawka330Band1Box0011_8.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0011_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_9_valid : leaf_relativeHlawka330Band1Box0011_9.Valid model_relativeHlawka330Band1Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0011_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_10_valid : leaf_relativeHlawka330Band1Box0011_10.Valid model_relativeHlawka330Band1Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0011_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_11_valid : leaf_relativeHlawka330Band1Box0011_11.Valid model_relativeHlawka330Band1Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0011_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_12_valid : leaf_relativeHlawka330Band1Box0011_12.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0011_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_13_valid : leaf_relativeHlawka330Band1Box0011_13.Valid model_relativeHlawka330Band1Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0011_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_14_valid : leaf_relativeHlawka330Band1Box0011_14.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0011_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_15_valid : leaf_relativeHlawka330Band1Box0011_15.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0011_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0011_16_valid : leaf_relativeHlawka330Band1Box0011_16.Valid model_relativeHlawka330Band1Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0011_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0011 : tree_relativeHlawka330Band1Box0011.Valid model_relativeHlawka330Band1Box0011 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0011_0_valid,leaf_relativeHlawka330Band1Box0011_1_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0011_2_valid,leaf_relativeHlawka330Band1Box0011_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0011_4_valid,leaf_relativeHlawka330Band1Box0011_5_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0011_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0011_7_valid,leaf_relativeHlawka330Band1Box0011_8_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0011_9_valid,leaf_relativeHlawka330Band1Box0011_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0011_11_valid,⟨leaf_relativeHlawka330Band1Box0011_12_valid,leaf_relativeHlawka330Band1Box0011_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0011_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0011_15_valid,leaf_relativeHlawka330Band1Box0011_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0011 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0011.orders model_relativeHlawka330Band1Box0011.signs := by
    simpa only [model_relativeHlawka330Band1Box0011,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0011.orders model_relativeHlawka330Band1Box0011.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0011.orders model_relativeHlawka330Band1Box0011.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0011.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0010_1_valid
    · exact cap_relativeHlawka330Band1Box0011_1_valid
    · exact cap_relativeHlawka330Band1Box0011_2_valid
    · exact cap_relativeHlawka330Band1Box0011_3_valid
    · exact cap_relativeHlawka330Band1Box0010_5_valid
    · exact cap_relativeHlawka330Band1Box0011_5_valid
  have hExtra : model_relativeHlawka330Band1Box0011.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0011.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0011,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0011.signs i (model_relativeHlawka330Band1Box0011.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0011 p (67/20 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n64,support_relativeHlawka330Band1Box0011,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0011 valid_relativeHlawka330Band1Box0011
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(537/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0010 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0011 p ha hb X h he ht

#print axioms solution
