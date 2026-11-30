-- Prove2me | solution 1 for Hlawka330.b2r43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:45:06.665572+00:00
-- url     : https://prove2.me/submissions/f7c78f42-5ac4-49b3-bdad-86beec6fae0a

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
private def cap_relativeHlawka330Band2Box0430_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_0_valid : cap_relativeHlawka330Band2Box0430_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_1_valid : cap_relativeHlawka330Band2Box0430_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_2_valid : cap_relativeHlawka330Band2Box0430_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_2) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_3_valid : cap_relativeHlawka330Band2Box0430_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_4_valid : cap_relativeHlawka330Band2Box0430_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_5_valid : cap_relativeHlawka330Band2Box0430_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_5) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_6_valid : cap_relativeHlawka330Band2Box0430_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_6) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0430_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0430_7_valid : cap_relativeHlawka330Band2Box0430_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0430_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0430 : ChartReplay 64 92 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 300492431529212058230009983163243227119738829348917649018767974199217448874521994056034134230707813621936135383732378269568761106522047068532035946481053764728775963699130172676025017357530545351609303830578651489711050343360120320948168500920631606073845883832092838264039808561945812629151231688501362510641190004768744188323341879113800272069347832472737823881191304026391870219180914783541770709137253258387490232691394280899480480440614134946480458950404110988533872595752436420180761880478671009566234191160742097857086395370465900808032563197260859385062242998662923227802790740345635597426720665825793992996670491610908324948349171360981932279549030513736964187267164574263315529459443193992600326249111240594838656248309759981971115108020863813679490894110559678655385334208347564812382976884992153979147737829096150215593173913901855680261763036437157518412417601660168801335441937485309718718862408570992543401621015140160340516629561605079635881465908794413252144421651101992651777640784197687110544153213719000357890082696388106803515583660053725232398010221749102733290095946550522939075236309527707260758372798208257135318048409075263585266796925210844248146979562589381100161868480149325064416444933041984933713567962733337190187004029138404460022025935442739506797514252251511915961583626670734277846722821763726923886887772038625047873471160309572047461134951847658522061274787380394747401697845002659128396584863909988301826055467116114033722512433407214811068573010825701188273438263478262303906778105658615230679975348722207074843591273737297409135913453782951709826945001613991867515010474941141997054602035094520279104114168025548577311458613271367465692298389576081704250673722621046235139906490013483287026951841527396335225511283254859905424479379687210017574172292236215462190790443023715354941763433900510847031471422656744128156919178718131472328874643858473732827303003799145786678886307438999379073219016455699680252318909442039312401038818906569457556396469208205239118623642069349350242619189535753446315155091398001652521933619509728883716450586876862419149716623702934465186927135362239249756792410287393328151125317092759187495423633300318229388234092663719425804062587509671682904115339037969885848264295309216810223984611382776723904069965953169149588535219552550106975402759670609244724209429976205655356648250681804978431253092525341039356021 j.val
  caps := ![cap_relativeHlawka330Band2Box0430_0,cap_relativeHlawka330Band2Box0430_1,cap_relativeHlawka330Band2Box0430_2,cap_relativeHlawka330Band2Box0430_3,cap_relativeHlawka330Band2Box0430_4,cap_relativeHlawka330Band2Box0430_5,cap_relativeHlawka330Band2Box0430_6,cap_relativeHlawka330Band2Box0430_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0430_0 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879984447298161094938793204150022591626473186250741991630142714196395280946369340553678278013435105269908551262657894695218667359422903690445008970394090483591106381762240902305236104064355580746153148466851935736699780213764062688919237864960129 (-104079256244244216980319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_1 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879816366449975876154914970043981217836846882141153699837648527616717122475575811320549644884650588793925519180612464544048891074512749121615922456839290099229717213941361022939281847447664183548058681853016105798789248922155290205900217150619777 (-52037373846578759442597/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_2 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879719133255140629376229979968119637376262476742528987536005690689183991080628457560998513107129707448409354324479495693433255123410301645747460987222451027679067103176694346820286383633044979591306129497280221338689193980297527069355611329253505 (-104072138232732679338069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_3 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879773415060133027841617541483952784070834048106315949411631231690620907306422534626824149937769999616938914014311729314074670202498106782919715150882534913498865634553266958873096599492956946098632577137255711529314510456071796593827537418399873 (-52036797862802285111523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_4 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879697670583684514804788534859234636157490621495257183319365755905897342361658002549269899124549174011670591848498900751118137089353744845570650535719580379242798312486652588165430383424461283120462058931480395920236630620230321120288781796827265 (-52035782240194780256523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_5 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3859728764595474350170911737034352584892243172286150556213187632391945635783891728775049033288858506925414958084761804936579903307032452847733336002235008347216627089303274165286850342229112820762423285807058872547012979081515487969868529770324097 (-103535904362149885776069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_6 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3880497415564728197332003026260063170826013772236791321571306107636289693064580132237047387839370827162277304132828139102133939202569609564777346300136606427845117613995581882905717309166570371759773617271892398715924988956792867961452671998210306 (-104093017413072682884171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_7 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3880105617622933047535764617154720333538578452052246022857716020345188426517662968027261348904973533525180682993648309390308496344272512306269452603565628749473276307921534220846824260309967301484368859239894811802436525729270498965639189564600578 (-52041253705417280996523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_8 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3880355746304960342248305512215813998730787409762202107353896281279383516022585583215501280970926460030743606829742782199885200343114145802386838497330234309178467911966765682397646274712514991383085459673224828094060955173880397627363264143405318 (-20817843172015548632343/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_9 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3880205715980220471563355700818526123603714605387172152838025248696269454800688618865503234905875295947735973785286678555267217061557737315059797454682292309419976036818633958980340849690438456709639344131390276316444617631631407302324731671851270 (-52042595341514757163023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_10 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879857676883142049789841221876884531996416214744890531505954218310506513368155732633317062235363708183776214006542324344329679167079494424248440593740638673643141011268841753837783951482715680074829450124317530032150026851083222913972636011311362 (-52037927773490736116523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_11 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879384325999201674961265389626607463811994745517087848861752153703640960881985172201479986162264143229705485859683009937019209354355033245056616578072891771841906624531905024544526055528369588170275631164907034701341833713072399054918134701601026 (-104063157952490035335069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_12 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879689908598133427282637054916597281996686600100289713173720151260049711889255141612783571678012506183746049058400039482636490466144733349972296541127886574143159125217171063249879972370985407775476748938720278973950106309191512645891406687744262 (-20814270996321393401943/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_13 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3879536414031520636956445457922435752264912866411355345079079555930227696509552082408440356349915899785190027154544081575315432942773636772711060787237811480608546596085494944866076369280857434786748887974270972294038237876085116624220053139206406 (-52033618564996458267369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0430_14 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3876389059125338845476309563165667936589871008214140960111281723573449941519476973173716084930760205084953978096861640179820356334718947923580978729399862046228135118016792751472651709972865142025624380315611187653833710800331772684050629152846087 (-103982810260597440600069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0430 : ChartTree 92 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0430_0)
            (.leaf leaf_relativeHlawka330Band2Box0430_1))
          (.leaf leaf_relativeHlawka330Band2Box0430_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0430_3)
          (.leaf leaf_relativeHlawka330Band2Box0430_4)))
      (.leaf leaf_relativeHlawka330Band2Box0430_5))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0430_6)
            (.leaf leaf_relativeHlawka330Band2Box0430_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0430_8)
            (.leaf leaf_relativeHlawka330Band2Box0430_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0430_10)
            (.leaf leaf_relativeHlawka330Band2Box0430_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0430_12)
            (.leaf leaf_relativeHlawka330Band2Box0430_13))))
      (.leaf leaf_relativeHlawka330Band2Box0430_14))

private def supportIndex_relativeHlawka330Band2Box0430 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0430_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0430.support (supportIndex_relativeHlawka330Band2Box0430 0 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0430_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band2Box0430.support (supportIndex_relativeHlawka330Band2Box0430 64 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0430 : ∀ j, ((model_relativeHlawka330Band2Box0430.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0430 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0430_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0430 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0430_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0430_0_valid : leaf_relativeHlawka330Band2Box0430_0.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_1_valid : leaf_relativeHlawka330Band2Box0430_1.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_2_valid : leaf_relativeHlawka330Band2Box0430_2.Valid model_relativeHlawka330Band2Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0430_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_3_valid : leaf_relativeHlawka330Band2Box0430_3.Valid model_relativeHlawka330Band2Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_4_valid : leaf_relativeHlawka330Band2Box0430_4.Valid model_relativeHlawka330Band2Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_5_valid : leaf_relativeHlawka330Band2Box0430_5.Valid model_relativeHlawka330Band2Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0430_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_6_valid : leaf_relativeHlawka330Band2Box0430_6.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_7_valid : leaf_relativeHlawka330Band2Box0430_7.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_8_valid : leaf_relativeHlawka330Band2Box0430_8.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_9_valid : leaf_relativeHlawka330Band2Box0430_9.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_10_valid : leaf_relativeHlawka330Band2Box0430_10.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_11_valid : leaf_relativeHlawka330Band2Box0430_11.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_12_valid : leaf_relativeHlawka330Band2Box0430_12.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0430_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_13_valid : leaf_relativeHlawka330Band2Box0430_13.Valid model_relativeHlawka330Band2Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0430_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0430_14_valid : leaf_relativeHlawka330Band2Box0430_14.Valid model_relativeHlawka330Band2Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0430_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0430 : tree_relativeHlawka330Band2Box0430.Valid model_relativeHlawka330Band2Box0430 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0430_0_valid,leaf_relativeHlawka330Band2Box0430_1_valid⟩,leaf_relativeHlawka330Band2Box0430_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0430_3_valid,leaf_relativeHlawka330Band2Box0430_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0430_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0430_6_valid,leaf_relativeHlawka330Band2Box0430_7_valid⟩,⟨leaf_relativeHlawka330Band2Box0430_8_valid,leaf_relativeHlawka330Band2Box0430_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0430_10_valid,leaf_relativeHlawka330Band2Box0430_11_valid⟩,⟨leaf_relativeHlawka330Band2Box0430_12_valid,leaf_relativeHlawka330Band2Box0430_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0430_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0430 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0430.orders model_relativeHlawka330Band2Box0430.signs := by
    simpa only [model_relativeHlawka330Band2Box0430,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0430.orders model_relativeHlawka330Band2Box0430.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0430.orders model_relativeHlawka330Band2Box0430.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0430.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0430_0_valid
    · exact cap_relativeHlawka330Band2Box0430_1_valid
    · exact cap_relativeHlawka330Band2Box0430_2_valid
    · exact cap_relativeHlawka330Band2Box0430_3_valid
    · exact cap_relativeHlawka330Band2Box0430_4_valid
    · exact cap_relativeHlawka330Band2Box0430_5_valid
    · exact cap_relativeHlawka330Band2Box0430_6_valid
    · exact cap_relativeHlawka330Band2Box0430_7_valid
  have hExtra : model_relativeHlawka330Band2Box0430.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0430.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0430,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0430.signs i (model_relativeHlawka330Band2Box0430.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0430 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0430,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0430 valid_relativeHlawka330Band2Box0430
private def model_relativeHlawka330Band2Box0431 : ChartReplay 64 46 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 414660753372987060565039864649990874608155521036755093977252093563767862228046179880651768894103746116740300163838735937837044808769379159438679132391122304162327039127307655389622534358544533264902016501652981448074341044859195539209508123630775532208202550874000895723637624313459757718213971079676985236563670456941194254455035421742571017048674071878379271442721005604990373789122217630825025101920903664284150374321985377276353083847571329416591656593707193911969288572725889793409157669301704838955516493051663948451854139671892371782696582969726481420220565240530161353973366765001575089729669121996952172900210251302519148338034578908959621813470443376548735655621497691002460467059778779353656455451879139903307647924823220576625116308126179273610230421155522457064199223296433636691634754272659156946112905898566277077275099185789708140398386731056143004615534321291998088805663086143942767884594474844420747655259560452242873045845682136181079236637184431060759404538128592792671087924214396236316435161001477616104325492487909385650358980806857262846767171550776833066447501998660602269295576928132413778990844081947588211489151710638162490056888167721933724542379079968795690984 j.val
  caps := ![cap_relativeHlawka330Band2Box0430_5,cap_relativeHlawka330Band2Box0430_3,cap_relativeHlawka330Band2Box0430_0,cap_relativeHlawka330Band2Box0430_4,cap_relativeHlawka330Band2Box0430_2,cap_relativeHlawka330Band2Box0430_6,cap_relativeHlawka330Band2Box0430_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0431_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3880016719446138866002314148032573984117063433161056181401807040382886552993344263435622469314624204794752718845874170130434276280055800863418805973468057879735877692073352476722827911146479464281132062991451994834336692212709566738373926714978560 (-104080122354083853417069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3877516109846083503202331877265195096557993701206462843322313449056481303275465802921113441778609404144981211385488311783333629188732974565447555651556571127434909925670575511757807078164410807524275636282319237472385111369967101957909037840969984 (-52006521642957075803523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3878385738744015580003081822212477524982920975792459432976650788150448754710082339029843126735072858970991614865115228301047115694388979919639950246016259965960309893033058266215814372998216059135435758022220982568728114720897532969843625993810177 (-104036372245001320317069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3879619920493519812875552435520332836221248070565880296463744861146045422637267570875006342308655790226635572014302517926206434790912249067665011004151531071372686058992667705465375743601217254868035819430685863986974317947854390597783614358401281 (-52034738711841052104369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3877571980513889734161610453084671634553156879278205021303219660102507242662474256122752881277415770911908294481958317505945414158808812306581673106831765591396826791598757237639361522357820070872896100007642130925933537277853169838840775554728066 (-104014545098646850257/23290000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3879672118544002550705772230668012778586624124249238452823568387729588488654131630301050119882094938865216179566478183128093736135116047720026251396366451004252898711903371612399613687502344707644798465907959323442591643492332192826152913359974658 (-52035440181311635134023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0431_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3876818260460592210723070451239758127872740901635367472067943310506562975047092393877224921815272012292984992564897688338486913794743199144971765989923048438773592532482106283004823938178507456405071347098850989227434154382303122278206315966718080 (-103994323821733489695069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0431 : ChartTree 46 7 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0431_0)
      (.leaf leaf_relativeHlawka330Band2Box0431_1))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0431_2)
          (.leaf leaf_relativeHlawka330Band2Box0431_3))
        (.leaf leaf_relativeHlawka330Band2Box0431_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0431_5)
        (.leaf leaf_relativeHlawka330Band2Box0431_6)))

private theorem support_relativeHlawka330Band2Box0431 : ∀ j, ((model_relativeHlawka330Band2Box0431.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0431_0_valid : leaf_relativeHlawka330Band2Box0431_0.Valid model_relativeHlawka330Band2Box0431 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0431_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_1_valid : leaf_relativeHlawka330Band2Box0431_1.Valid model_relativeHlawka330Band2Box0431 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0431_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_2_valid : leaf_relativeHlawka330Band2Box0431_2.Valid model_relativeHlawka330Band2Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0431_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_3_valid : leaf_relativeHlawka330Band2Box0431_3.Valid model_relativeHlawka330Band2Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0431_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_4_valid : leaf_relativeHlawka330Band2Box0431_4.Valid model_relativeHlawka330Band2Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0431_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_5_valid : leaf_relativeHlawka330Band2Box0431_5.Valid model_relativeHlawka330Band2Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0431_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0431_6_valid : leaf_relativeHlawka330Band2Box0431_6.Valid model_relativeHlawka330Band2Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0431_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0431 : tree_relativeHlawka330Band2Box0431.Valid model_relativeHlawka330Band2Box0431 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0431_0_valid,leaf_relativeHlawka330Band2Box0431_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0431_2_valid,leaf_relativeHlawka330Band2Box0431_3_valid⟩,leaf_relativeHlawka330Band2Box0431_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0431_5_valid,leaf_relativeHlawka330Band2Box0431_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0431 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0431.orders model_relativeHlawka330Band2Box0431.signs := by
    simpa only [model_relativeHlawka330Band2Box0431,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0431.orders model_relativeHlawka330Band2Box0431.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0431.orders model_relativeHlawka330Band2Box0431.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0431.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0430_5_valid
    · exact cap_relativeHlawka330Band2Box0430_3_valid
    · exact cap_relativeHlawka330Band2Box0430_0_valid
    · exact cap_relativeHlawka330Band2Box0430_4_valid
    · exact cap_relativeHlawka330Band2Box0430_2_valid
    · exact cap_relativeHlawka330Band2Box0430_6_valid
    · exact cap_relativeHlawka330Band2Box0430_7_valid
  have hExtra : model_relativeHlawka330Band2Box0431.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0431.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0431,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0431.signs i (model_relativeHlawka330Band2Box0431.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0431 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0431,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0431 valid_relativeHlawka330Band2Box0431
private def model_relativeHlawka330Band2Box0432 : ChartReplay 64 40 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 2009323221928887824993144642693684313718276770303049814175810169047403418384028757641060656990124524949046664831199343279624629865303417923145889787376607323582952290516650365184349075779557676961414627020008485522664445053652930092903853972769669047565452667358819356639218701164287431508478353572265396678843249609221726687480395512841677449706487094974213139546249090195002279729434979830085802151108549404522387145369680934994384211834229438679209725220315559531194246161862761901920643958863293423369647364375784302912997663993202675392966892368469060160745959205669523870900246178127072039528019611776919183009792756386828784392362751964288274865320303963726581473596518611197351366200644494080405953076013693884017238624718920192000836124235860181276602795825844647742189001691909079767949499750013057169574396434145925491854199203382440932082312732892624058663240592886781471206574472199646012480645111054691950540220996566504137732469264686652833421202201781758660870564385509516959029794972413290176530524259264663205667874735 j.val
  caps := ![cap_relativeHlawka330Band2Box0430_0,cap_relativeHlawka330Band2Box0430_5,cap_relativeHlawka330Band2Box0430_2,cap_relativeHlawka330Band2Box0430_6,cap_relativeHlawka330Band2Box0430_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0432_0 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3880218921774430053014028170038885377793795728378984170580826672241064337049497105992928310493219299682858232387168445530638297385725157256572049680038598814276813509452548239754078864329650128606719534871976526668879600559039552103017188182343809 (-52042773098951262184023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_1 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3880051492099529070350031193133121592580987920154620366027084951053405808483290953732424201223087627859946992393716660716675940971320587445220972653005362958054054393439168807378333164520797098152916636365294091101002418696005476041693030396834050 (-52040526649066607546523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_2 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3879130576793712725840288402845212117926124249304409830025284486662950522742831837818563929973400504814593163183112715461291660147085154196890927474934901790188548575273344275256627963577008825320465869978952324655584791064253702032081541979738242 (-20811270280903779465543/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_3 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3876247494053296292168451286855806231361970921189704972275325278959978105940128015024917670744919464544425278246808779851879648944649516846288047623013748384689569989229688411825868519979330667793598163975220213271620980567240351691669722950643972 (-51989507194681045259523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_4 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3879842960366913067303180321554350072535994471412142593395188405663525626662535895377746239105687486948127398836362278323964085825392263809024233552741289719010476448693290432057624945131139756528557381316043084449096694629997396909807218363838722 (-104075460980987524224069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_5 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3879100206071725597748271819766703853888538352755251213506913569320803819358111356732944108605187523810052570268384947511029263682308904444055408929698405148230383627737019471332029214343485431007794465965485216233224582156673609818787726214058114 (-20811107289603619144743/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0432_6 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3877355895171174928489363545324293955964125346329009331684047038517612130014627399392351995844435678576163075402138333496782372386323626489325984774271212907512525035196188600882865756134938777777713098907645696282724084131069853477065375564280068 (-104008745276769014898069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0432 : ChartTree 40 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0432_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0432_1)
          (.leaf leaf_relativeHlawka330Band2Box0432_2))
        (.leaf leaf_relativeHlawka330Band2Box0432_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0432_4)
          (.leaf leaf_relativeHlawka330Band2Box0432_5))
        (.leaf leaf_relativeHlawka330Band2Box0432_6)))

private theorem support_relativeHlawka330Band2Box0432 : ∀ j, ((model_relativeHlawka330Band2Box0432.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0432_0_valid : leaf_relativeHlawka330Band2Box0432_0.Valid model_relativeHlawka330Band2Box0432 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0432_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_1_valid : leaf_relativeHlawka330Band2Box0432_1.Valid model_relativeHlawka330Band2Box0432 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0432_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_2_valid : leaf_relativeHlawka330Band2Box0432_2.Valid model_relativeHlawka330Band2Box0432 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0432_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_3_valid : leaf_relativeHlawka330Band2Box0432_3.Valid model_relativeHlawka330Band2Box0432 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0432_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_4_valid : leaf_relativeHlawka330Band2Box0432_4.Valid model_relativeHlawka330Band2Box0432 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0432_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_5_valid : leaf_relativeHlawka330Band2Box0432_5.Valid model_relativeHlawka330Band2Box0432 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0432_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0432_6_valid : leaf_relativeHlawka330Band2Box0432_6.Valid model_relativeHlawka330Band2Box0432 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0432) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0432_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0432 : tree_relativeHlawka330Band2Box0432.Valid model_relativeHlawka330Band2Box0432 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0432_0_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0432_1_valid,leaf_relativeHlawka330Band2Box0432_2_valid⟩,leaf_relativeHlawka330Band2Box0432_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0432_4_valid,leaf_relativeHlawka330Band2Box0432_5_valid⟩,leaf_relativeHlawka330Band2Box0432_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0432 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0432.orders model_relativeHlawka330Band2Box0432.signs := by
    simpa only [model_relativeHlawka330Band2Box0432,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0432.orders model_relativeHlawka330Band2Box0432.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0432.orders model_relativeHlawka330Band2Box0432.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0432.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0430_0_valid
    · exact cap_relativeHlawka330Band2Box0430_5_valid
    · exact cap_relativeHlawka330Band2Box0430_2_valid
    · exact cap_relativeHlawka330Band2Box0430_6_valid
    · exact cap_relativeHlawka330Band2Box0430_7_valid
  have hExtra : model_relativeHlawka330Band2Box0432.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0432.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0432,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0432.signs i (model_relativeHlawka330Band2Box0432.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0432 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0432,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0432 valid_relativeHlawka330Band2Box0432
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(55/16 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0430 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0431 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0432 p ha hb X h he ht

#print axioms solution
