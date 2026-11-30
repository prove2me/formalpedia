-- Prove2me | solution 1 for Hlawka330.b0r85
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:53:52.837628+00:00
-- url     : https://prove2.me/submissions/7d9d24f2-4537-452b-a701-eb59c6b2526e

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

def gridExponentsRelative107d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223657516902, 10223657516905), (10448788019524, 10448788019527), (10675378669788, 10675378669791),
  (10903416932089, 10903416932092), (11132890561808, 11132890561811), (11363787594422, 11363787594425), (11596096335179, 11596096335182),
  (11829805349284, 11829805349287), (12064903452582, 12064903452585), (12301379702698, 12301379702701), (12539223390597, 12539223390600),
  (12778424032560, 12778424032563), (13018971362529, 13018971362532), (13260855324815, 13260855324818), (13504066067133, 13504066067136),
  (13748593933962, 13748593933965), (13994429460196, 13994429460199), (14241563365078, 14241563365081), (14489986546399, 14489986546402),
  (14739690074949, 14739690074952), (14990665189201, 14990665189204), (15242903290221, 15242903290224), (15496395936794, 15496395936797),
  (15751134840742, 15751134840745), (16007111862442, 16007111862445), (16264319006514, 16264319006517), (16522748417694, 16522748417697),
  (16782392376858, 16782392376861), (17043243297203, 17043243297206), (17305293720582, 17305293720585), (17568536313968, 17568536313971),
  (17832963866061, 17832963866064), (18098569284018, 18098569284021), (18365345590298, 18365345590301), (18633285919633, 18633285919636),
  (18902383516101, 18902383516104), (19172631730306, 19172631730309), (19444024016657, 19444024016660), (19716553930746, 19716553930749),
  (19990215126812, 19990215126815), (20265001355296, 20265001355299), (20540906460478, 20540906460481), (20817924378195, 20817924378198),
  (21096049133634, 21096049133637), (21375274839200, 21375274839203), (21655595692448, 21655595692451), (21937005974094, 21937005974097),
  (22219500046078, 22219500046081), (22503072349696, 22503072349699), (22787717403788, 22787717403791), (23073429802988, 23073429802991),
  (23360204216019, 23360204216022), (23648035384053, 23648035384056), (23936918119106, 23936918119109), (24226847302500, 24226847302503),
  (24517817883353, 24517817883356), (24809824877128, 24809824877131), (25102863364217, 25102863364220), (25396928488569, 25396928488572),
  (25692015456359, 25692015456362), (25988119534693, 25988119534696), (26285236050354, 26285236050357), (26583360388577, 26583360388580),
  (26882487991867, 26882487991870)
]

def supportGridRelative107d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative107d32n64[i.val]!⟩

theorem supportGridValidRelative107d32n64 : supportGridRelative107d32n64.Valid (107/75:ℚ) (107/75:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (267/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (461649685477/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1589923483957/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2461649685477/2000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2461649685477/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(267/80:ℚ)) ⟨2461649685477, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6949085955671/5000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6949085955671/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(267/80:ℚ)) ⟨6949085955671, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (267/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118694827/97900000:ℚ),(430460037/195800000:ℚ),(22401/31250:ℚ),(461649685477/2000000000000:ℚ),(1589923483957/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0850_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_0_valid : cap_relativeHlawka330Band0Box0850_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_1_valid : cap_relativeHlawka330Band0Box0850_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_2_valid : cap_relativeHlawka330Band0Box0850_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_2) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_3_valid : cap_relativeHlawka330Band0Box0850_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_3) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_4_valid : cap_relativeHlawka330Band0Box0850_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_4) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_5_valid : cap_relativeHlawka330Band0Box0850_5.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_5) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_6_valid : cap_relativeHlawka330Band0Box0850_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_6) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1052917/50000000:ℚ),(1168121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_7_valid : cap_relativeHlawka330Band0Box0850_7.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_7) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0850_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9953187271427/10000000000000:ℚ),(420883/20000000:ℚ),(420883/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0850_8_valid : cap_relativeHlawka330Band0Box0850_8.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0850_8) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0850 : ChartReplay 64 92 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 301302063565169373517277541303463813549765294871447956560245288257537940543907929792923101347725926435990809605146421727928978482751997936497589572882230448932887321019642557049809784945680300367093680797142481494436196015693399300133523008514322781420657088154752132337259461146268350982716147841705385937740066201708714923502018791282113834799417681548128666214545173333785965355791539929436024855945606749606098680427369993866584413822753389623485692530256272555207413881267649275445463066182374639325134790733994326456662580618170737136994743590452333688800628667964358907109262220852085804003976951608707611210574071790751444967512729329913051498825683332292459332781953056272099524729462117870402650865335211640809901139525748421473851823747060269436865586235745130388941649338127146355909409733598971314566699858597306602338314720332840646455368345927667118320150824747989586381521651503640895103149710516894253697982183474690339279804816732354762033856463269526720636299317165629205123431894315765399960399229468582981973568228186942834072163326251229756560195338499307714041029926578346970543583008475224282163397639923055320215813264514762792633105631492048640616801154617281481973679088145801039284866025308726166347521860012343924074651479086061139501990401686739128638725859136846483200038947267378590732101938672526705655235481873859098267828686414469091692841364177120610288543655182201419276885867791419432077667348046681149785864390002280998368763338525712733716985805436784808902647953203423002002413720656718455220462658361719155720642123545556404303948285838270625217917543077583353987819510922593668449664140285963933769371249898549128113778068786067622784991419867440784059002366887387782803104345006770010838030509539033357360462223822074131635965151338457745305495090668610647122103484920322834600332770371084483664225561613125889974278852323180768375725508934698528557831043630107149051942635580363741782061493526205134128324077507382951575858365046719711483497845535663634918877258930587451348885954618610589673038272327877229580324037841778624970722506844459219077169320571354239288021717423869684747097327892435516768486787504727099284677184349864533054746429953065555257630240908493269129087025595903420635691027285202172158914300986470599606381713792142378394410079337596984254677778628607907300097372795393487389399563062044135106022173187148356061764 j.val
  caps := ![cap_relativeHlawka330Band0Box0850_0,cap_relativeHlawka330Band0Box0850_1,cap_relativeHlawka330Band0Box0850_2,cap_relativeHlawka330Band0Box0850_3,cap_relativeHlawka330Band0Box0850_4,cap_relativeHlawka330Band0Box0850_5,cap_relativeHlawka330Band0Box0850_6,cap_relativeHlawka330Band0Box0850_7,cap_relativeHlawka330Band0Box0850_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0850_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709973208934788733462543753891673214992205094076122385284743547646664932794024042957618749657289651164969538749410311803262483213895897207063215580884832725403587254482125131270440253298041085005887609847798018518760696564773414741509036511027456 (-522911480895221430611307/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709139941553061260196805604840266925439370388822865915493364219578092136784490932600437890855638033915763891594411077246876385165438272811044673299259381870318141098343184752044592114681341222786822316460281308975835661816560603886913797396308096 (-209117616534310215594403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3708398515651373823656511827970363822249910452608452235394939842426305896491330047239588881232391272350125464408273033111425199958649569286998285811753820101700247489440789766112221312613215768888838179512739385379771809889461517947191637707022595 (-1045379074647956349164313/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3702019908673040291878915617038996583666399688313849129162437024607240969477540402639977845429171308406246370932241996901959132169123065034459129696998523054290147848270910943235189029630559292281611839918935322288754705699087725702759054158647426 (-1043580982875514389977241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3711029568283772443856100967412535516720525361899306945107191464170865173938665503732377118856623907736759865050332372326117171104865679896512863890180111818008589397011990770689055525747565944480740559430990248911423256150852916100369802287341830 (-1046120747226404180735799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710087633104333822483466695334952079835060291898626402257933517844160674074295008359933557431845821068544737934808359287302962986169209703741013976105270621760929805481747660269423136740421278916491377801998642669869954916882211074286294463111424 (-1045855227560460836087601/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3708841053015493365709228633894084749084454442250238937990018896191793927427678454636679873648413758091828856153149945844556725576641925101129008003031301281042273050130446178858920044693286030801464545052051543809225802019699637804903353993281664 (-209100767672166067659403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710120895035704117236637593007921214659539074405049118497530671440513944414718354054329523103029277142088233042169333896284672738748308001750037766189388790269498207999486756594353184702987683997425525545422099687257533360503927267974032099860739 (-1045864609168699473231429/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710535457995523636767509701416027706261935520869478684201651566665093220770417389373986670725720301469337660192662907379176742531255507612299735830725025061639686859990849312492727233648417321093860026844377718486556129804415668506188530628911363 (-209196292756973115192777/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709315732292933815761187101099247477389312588748007331421945139663829369591977710678806540137135538533316075333060466196752537079694144850837207969317902346838391174564570316881066189421647894605110258898001249128779610551842828635377107503112451 (-32676176045531809507179/7648437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710551763374566603238914778335342111107411294548134924851359235983167441201856583225105344466304142722094194113486998467480183001054365634502409557891659905919813406553216576446033005980902386280104501896861811501943999581984648847964404752121986 (-522993031196153404470721/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710847682561956685020956265643598264952792986911119373089901643908250132961397666281031571647884758091557223048210421156544774683425117516220609245933564645376382717429998864776827451306495657334502147074877598833145994722672401194532043498938624 (-261517373051858543322843/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709506265595967443152293963754602840018352888942212838675623336354837342619974495829880249026208458928062795227086599558118799970820852644834925637575940582156389166258557449709266240413745386622739530342812436282360433444130359000634151559118976 (-522845672600497228287893/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_13 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709778482075803672572967770576169802058377503184042300772548080546368937192469483448831272850491028840816635680216426572328900383180798195356374709095126322451418679678119347139622621639181737695983353212360651387018338701646043500299317236949248 (-41830723866697782009/9790000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_14 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3709060055614523630927247676355638183816870536140590406231295631443396460231933465474280458010661272720801603467265990868486971741016573818229035462938486501240270731988958034634072330794236713013400822830689071118690450902428970008620405819523200 (-1045565557990411031393929/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0850_15 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3710623522670514071342777087345862475102814244510959202461372740554216540550794174343375983090500254344864083477924886892688503296142617762712901765305235715378901873362111695085503392528465002075986629837428972566400221268390978508594555475009666 (-1046006295422778486583071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0850 : ChartTree 92 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0850_0)
            (.leaf leaf_relativeHlawka330Band0Box0850_1))
          (.leaf leaf_relativeHlawka330Band0Box0850_2))
        (.leaf leaf_relativeHlawka330Band0Box0850_3))
      (.leaf leaf_relativeHlawka330Band0Box0850_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0850_5)
              (.leaf leaf_relativeHlawka330Band0Box0850_6))
            (.leaf leaf_relativeHlawka330Band0Box0850_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0850_8)
            (.leaf leaf_relativeHlawka330Band0Box0850_9)))
        (.leaf leaf_relativeHlawka330Band0Box0850_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0850_11)
            (.leaf leaf_relativeHlawka330Band0Box0850_12))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0850_13)
            (.leaf leaf_relativeHlawka330Band0Box0850_14)))
        (.leaf leaf_relativeHlawka330Band0Box0850_15)))

private def supportIndex_relativeHlawka330Band0Box0850 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0850_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0850.support (supportIndex_relativeHlawka330Band0Box0850 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0850_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band0Box0850.support (supportIndex_relativeHlawka330Band0Box0850 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0850 : ∀ j, ((model_relativeHlawka330Band0Box0850.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0850 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0850_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0850 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0850_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0850_0_valid : leaf_relativeHlawka330Band0Box0850_0.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0850_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_1_valid : leaf_relativeHlawka330Band0Box0850_1.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0850_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_2_valid : leaf_relativeHlawka330Band0Box0850_2.Valid model_relativeHlawka330Band0Box0850 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0850_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_3_valid : leaf_relativeHlawka330Band0Box0850_3.Valid model_relativeHlawka330Band0Box0850 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0850_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_4_valid : leaf_relativeHlawka330Band0Box0850_4.Valid model_relativeHlawka330Band0Box0850 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0850_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_5_valid : leaf_relativeHlawka330Band0Box0850_5.Valid model_relativeHlawka330Band0Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0850_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_6_valid : leaf_relativeHlawka330Band0Box0850_6.Valid model_relativeHlawka330Band0Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0850_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_7_valid : leaf_relativeHlawka330Band0Box0850_7.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0850_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_8_valid : leaf_relativeHlawka330Band0Box0850_8.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0850_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_9_valid : leaf_relativeHlawka330Band0Box0850_9.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0850_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_10_valid : leaf_relativeHlawka330Band0Box0850_10.Valid model_relativeHlawka330Band0Box0850 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0850_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_11_valid : leaf_relativeHlawka330Band0Box0850_11.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0850_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_12_valid : leaf_relativeHlawka330Band0Box0850_12.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0850_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_13_valid : leaf_relativeHlawka330Band0Box0850_13.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0850_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_14_valid : leaf_relativeHlawka330Band0Box0850_14.Valid model_relativeHlawka330Band0Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0850_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0850_15_valid : leaf_relativeHlawka330Band0Box0850_15.Valid model_relativeHlawka330Band0Box0850 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0850) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0850_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0850 : tree_relativeHlawka330Band0Box0850.Valid model_relativeHlawka330Band0Box0850 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0850_0_valid,leaf_relativeHlawka330Band0Box0850_1_valid⟩,leaf_relativeHlawka330Band0Box0850_2_valid⟩,leaf_relativeHlawka330Band0Box0850_3_valid⟩,leaf_relativeHlawka330Band0Box0850_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0850_5_valid,leaf_relativeHlawka330Band0Box0850_6_valid⟩,leaf_relativeHlawka330Band0Box0850_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0850_8_valid,leaf_relativeHlawka330Band0Box0850_9_valid⟩⟩,leaf_relativeHlawka330Band0Box0850_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0850_11_valid,leaf_relativeHlawka330Band0Box0850_12_valid⟩,⟨leaf_relativeHlawka330Band0Box0850_13_valid,leaf_relativeHlawka330Band0Box0850_14_valid⟩⟩,leaf_relativeHlawka330Band0Box0850_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0850 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0850.orders model_relativeHlawka330Band0Box0850.signs := by
    simpa only [model_relativeHlawka330Band0Box0850,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0850.orders model_relativeHlawka330Band0Box0850.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0850.orders model_relativeHlawka330Band0Box0850.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0850.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0850_0_valid
    · exact cap_relativeHlawka330Band0Box0850_1_valid
    · exact cap_relativeHlawka330Band0Box0850_2_valid
    · exact cap_relativeHlawka330Band0Box0850_3_valid
    · exact cap_relativeHlawka330Band0Box0850_4_valid
    · exact cap_relativeHlawka330Band0Box0850_5_valid
    · exact cap_relativeHlawka330Band0Box0850_6_valid
    · exact cap_relativeHlawka330Band0Box0850_7_valid
    · exact cap_relativeHlawka330Band0Box0850_8_valid
  have hExtra : model_relativeHlawka330Band0Box0850.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0850.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0850,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0850.signs i (model_relativeHlawka330Band0Box0850.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0850 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0850,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0850 valid_relativeHlawka330Band0Box0850
private def model_relativeHlawka330Band0Box0851 : ChartReplay 64 108 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 519622813321426293917407874611640278942772696079904247242698375870372250492558239740746138156694223752310422909475157099810939777380850046770566949165607687527470903754712072098920485700249796529292965555490608830740793369842320788940462121285692824344862329112177508291990163582241726232464241472062581356527798944474537697674077869303858017541108201638614335837747198298140347503662485824973221198536090612878529851204112826279391696656866669171187577694350882736993416637566569808069203940433329121410095247891891499474279755234048831575124609776672783334047456178709201431646716522300010860488310114797054570373832193494634763286101434822034646625436002794029766830160223723359163131681518815136570525914839358587809825688647257641537221835022863475223632652548759714705978171506204765824192840014738812560096466584397401108104158425487066645811801813934042921935917118136286735267091024728377703141630422029834169775881778039213748059236778857050443395232463910450160308874391939142603985002846684935887057292690437029729186939218443186903896525882134792521326554042027013154601396183527995972219902827847356805031859416688235856140943838530522538848394469761345578218964942076483928915864112172700348048976778533517017229783778512311051499935525372841701762304906085440954707060524888890804060470571360276098070211111887388731943460939017063930886503136684190131323508889526925187887632837854062549454412876243602063676285030218338985400699912010108139898259285652780339708077601479034249505232862425534500748616937527685941189874528971328182214490807852195522131488618394331404488132662604239947573897876789715508090256135387331531687072853970033805486733555126369191846101000774416043256041141604807874427545969429832840340130983937438942238026282294638923987303075166699280786466413433222347133295277753376464245525849807866246546525427876532448252107445417195916908303505249275016756807742526991405450377742852207167389476282176779722751496934413933560605131114123151629142141940527013270184159680276740836180204368269651606601154499668040020739979066421312111561814753997410936772890905832787114215544600478865568419600545437441431644905581111239595779653090662974486454373295654458033464258324301799564623035349443035699171768252606004472520823917305200510350956589633610373228489236794145612594849982300499876616641007263955578653817648126929613391176539682836358459731564278940892445969775843138719524777206074881716812555709428286748657976460714797693928659479860286549217480235359742907850520528723983123824892259660260929653676889328221203670236762519234285910226004023028515976774944727466314421631240780633758116372072941885657177820236509833248477534602486507161047161659973842977236975269214825259204870741243819825378008808605692073980959965663018941787587689848627875655591 j.val
  caps := ![cap_relativeHlawka330Band0Box0850_0,cap_relativeHlawka330Band0Box0850_1,cap_relativeHlawka330Band0Box0850_2,cap_relativeHlawka330Band0Box0850_3,cap_relativeHlawka330Band0Box0850_8,cap_relativeHlawka330Band0Box0850_5,cap_relativeHlawka330Band0Box0850_6,cap_relativeHlawka330Band0Box0850_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0851_0 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3711208614890068147790345477098654115592751933155181583753885810695317451724061177384502663198062145774692245339832971822937769184896188466601990464666815710055772264856966766601951159437260658773858590697063537375858499484424844871793569527193856 (-5230856208515607489/1223750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_1 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3710969451966151148869075123488605192373632282493941012560314628117214123215584362742673342362636751281667606933627726691120847760284750071098469729564181618397914096287570857460746093523875880589798908466050455628740755374468146918832596027924738 (-1046103801765765319463457/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_2 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3711151910720457429981594012509695377922714866320961231295044200952359725758926681554880093784628637119409115306838284424853789430058755361523951419576165408819324795753111232668352074770529336068632574277685455681635573104596387269377874218672384 (-523077624587553493295293/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_3 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3710933012309152895307272112156479181561171343813733532578944426972262134430853501178927039402177439414641977467568457429905961146662784179132226305619720803586949645932040708505364927656362206791004881175013558407962456692988760432688700060819714 (-10460935349772714009543/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_4 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3711011439619533205947161286133389583069778226092558960812156284225122446334959610308405330336918165542160365285627968511464558949632022664035288001075001555914468467779515222228086316266745169452877128559746415997478500400505621633819852512911619 (-1046115632936028329722871/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_5 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3710942832002282701351529439400056170527202511404594035532421320117985148579714526324303878996272118511113418196351237168717193518093770754089781832550065407808345518382401752112271927060200046739263235900644556086383993034895093022921559523942659 (-10460963104425754538793/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_6 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709784082166050287671013228322266260202476416042614582901078578122621913232626030157742335679753336216148986099774095931859201238909678842313125689531418260037041466490537258439322034019278347850154247254654943676190009900000406553890830079451392 (-1045769699955398662813029/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_7 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709716490379123200511292820163055293050438569219038124971626718326262680363658233042282856734555983827680018767545445776240092638366874712686602772166966038937342622240201250160198790801883269762985656231333514381354720380297272830439745702289666 (-1045750614069174530972443/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_8 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709911425613559168981602474745096033765944520242970728729728006389788997130471651128941020142064767026513021744421570115480369081571181054926414294011781903339398399350457879958906689690970479222384625998007646156137904157985662975702666860257536 (-130725692696992531578609/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_9 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709883347021532732955006724877847807060045868354626412736603421678015083138344068701013385775878439055631574316315287390803991422136545795108481355203172006109885528215992028207011835891025053753046921244994257354387059366714791394415377026081026 (-209159528884630622843943/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_10 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709437163087020183137570785282485818750658777305435725740399082365157961804405946832719984864345977106799989396661883629160156915628769833010998964326298547271773131913872851044530593686006363433276126081229838279099412768013854081164194824466562 (-1045671883443418417802241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_11 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3710574606533385532532636913304192896466310046410268380899868895254658350888014344421025368189694514149870063364600036487061215903996027511382644259707725386945972639320183513090953263335121398016501046693933830553356009229345733128758258232942854 (-1045992514660776515060799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_12 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3708118719514506872557642108365660428391609882414547499797448425587324604310394777818501278924906918718476512709317785785503243219045448623519661586791474602667239000396384458102271117150134831424496321579825039309884864059049897909955670186352899 (-261325058005307304329307/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_13 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3709807602545084245076793785484945223185977628505237007368710354945103369666894757214351118262292423255987639190762119620946134502544997926514462240981383942325995883427075485008317995292729447619644069637772459910609210131383923877679251659645187 (-130722037033772301177207/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0851_14 : ReplayLeaf 108 8 := (decodeReplayLeaf 16 3706345157910018015813285096889729338274324195156065977520972726250431173786376374313667025753596968322572248574631632449861874998055266419478702781268840623349711140606290237886054682521805084528474493828985022223241933722633304681647890811084930 (-1044800255584897069033071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0851 : ChartTree 108 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0851_0)
            (.leaf leaf_relativeHlawka330Band0Box0851_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0851_2)
            (.leaf leaf_relativeHlawka330Band0Box0851_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0851_4)
            (.leaf leaf_relativeHlawka330Band0Box0851_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0851_6)
              (.leaf leaf_relativeHlawka330Band0Box0851_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0851_8)
              (.leaf leaf_relativeHlawka330Band0Box0851_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0851_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0851_11)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0851_12)
          (.leaf leaf_relativeHlawka330Band0Box0851_13))
        (.leaf leaf_relativeHlawka330Band0Box0851_14)))

private def supportIndex_relativeHlawka330Band0Box0851 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0851_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0851.support (supportIndex_relativeHlawka330Band0Box0851 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0851_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band0Box0851.support (supportIndex_relativeHlawka330Band0Box0851 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0851 : ∀ j, ((model_relativeHlawka330Band0Box0851.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0851 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0851_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0851 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0851_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0851_0_valid : leaf_relativeHlawka330Band0Box0851_0.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0851_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_1_valid : leaf_relativeHlawka330Band0Box0851_1.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0851_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_2_valid : leaf_relativeHlawka330Band0Box0851_2.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0851_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_3_valid : leaf_relativeHlawka330Band0Box0851_3.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0851_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_4_valid : leaf_relativeHlawka330Band0Box0851_4.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0851_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_5_valid : leaf_relativeHlawka330Band0Box0851_5.Valid model_relativeHlawka330Band0Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0851_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_6_valid : leaf_relativeHlawka330Band0Box0851_6.Valid model_relativeHlawka330Band0Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0851_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_7_valid : leaf_relativeHlawka330Band0Box0851_7.Valid model_relativeHlawka330Band0Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0851_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_8_valid : leaf_relativeHlawka330Band0Box0851_8.Valid model_relativeHlawka330Band0Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0851_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_9_valid : leaf_relativeHlawka330Band0Box0851_9.Valid model_relativeHlawka330Band0Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0851_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_10_valid : leaf_relativeHlawka330Band0Box0851_10.Valid model_relativeHlawka330Band0Box0851 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0851_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_11_valid : leaf_relativeHlawka330Band0Box0851_11.Valid model_relativeHlawka330Band0Box0851 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0851_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_12_valid : leaf_relativeHlawka330Band0Box0851_12.Valid model_relativeHlawka330Band0Box0851 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0851_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_13_valid : leaf_relativeHlawka330Band0Box0851_13.Valid model_relativeHlawka330Band0Box0851 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0851_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0851_14_valid : leaf_relativeHlawka330Band0Box0851_14.Valid model_relativeHlawka330Band0Box0851 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0851) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0851_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0851 : tree_relativeHlawka330Band0Box0851.Valid model_relativeHlawka330Band0Box0851 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0851_0_valid,leaf_relativeHlawka330Band0Box0851_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0851_2_valid,leaf_relativeHlawka330Band0Box0851_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0851_4_valid,leaf_relativeHlawka330Band0Box0851_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0851_6_valid,leaf_relativeHlawka330Band0Box0851_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0851_8_valid,leaf_relativeHlawka330Band0Box0851_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0851_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0851_11_valid,⟨⟨leaf_relativeHlawka330Band0Box0851_12_valid,leaf_relativeHlawka330Band0Box0851_13_valid⟩,leaf_relativeHlawka330Band0Box0851_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0851 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0851.orders model_relativeHlawka330Band0Box0851.signs := by
    simpa only [model_relativeHlawka330Band0Box0851,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0851.orders model_relativeHlawka330Band0Box0851.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0851.orders model_relativeHlawka330Band0Box0851.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0851.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0850_0_valid
    · exact cap_relativeHlawka330Band0Box0850_1_valid
    · exact cap_relativeHlawka330Band0Box0850_2_valid
    · exact cap_relativeHlawka330Band0Box0850_3_valid
    · exact cap_relativeHlawka330Band0Box0850_8_valid
    · exact cap_relativeHlawka330Band0Box0850_5_valid
    · exact cap_relativeHlawka330Band0Box0850_6_valid
    · exact cap_relativeHlawka330Band0Box0850_7_valid
  have hExtra : model_relativeHlawka330Band0Box0851.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0851.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0851,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0851.signs i (model_relativeHlawka330Band0Box0851.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0851 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0851,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0851 valid_relativeHlawka330Band0Box0851
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(107/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0850 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0851 p ha hb X h he ht

#print axioms solution
