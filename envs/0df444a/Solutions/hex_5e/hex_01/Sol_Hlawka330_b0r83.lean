-- Prove2me | solution 1 for Hlawka330.b0r83
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:53:49.213683+00:00
-- url     : https://prove2.me/submissions/3331010c-95f3-4739-9c6c-0c5070afa304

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
private def cap_relativeHlawka330Band0Box0830_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_0_valid : cap_relativeHlawka330Band0Box0830_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_1_valid : cap_relativeHlawka330Band0Box0830_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_2_valid : cap_relativeHlawka330Band0Box0830_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_2) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_3_valid : cap_relativeHlawka330Band0Box0830_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_3) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_4_valid : cap_relativeHlawka330Band0Box0830_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_4) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_5_valid : cap_relativeHlawka330Band0Box0830_5.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_5) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_6_valid : cap_relativeHlawka330Band0Box0830_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_6) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9953187271427/10000000000000:ℚ),(420883/20000000:ℚ),(420883/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_7_valid : cap_relativeHlawka330Band0Box0830_7.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_7) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0830_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1052917/50000000:ℚ),(1168121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0830_8_valid : cap_relativeHlawka330Band0Box0830_8.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0830_8) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0830 : ChartReplay 64 152 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 69395617966969721607308428680901349403175602139766101840612700780584606002216591296730986611569264228903204906359733474438494961081722141995262618376351464041806759539726192601448226214028544189819485774863143500301076940476097513246925862479749376777352698653395853070481711635602861021825024043899800080013612411852061286803719885859106575465395922257304582336019254873088228405307267250916194479886421897637062192235609488445702404551716361978140596266244282389870577000908005736425372648787205754491748864097093840702881227992819720742067337005349945206173955790614084907761777889212679120284047828164167961908755166947311433639486087111295825965886955180043598781004472631654389561071369362380081806595609721273274326742378366006324416313111874245404421830069611020793806399128897648602931578430040097234338647226772836102447751278024368173707334225869994490290258963071333091544417806675042092749516989607894805733704880074790551978493206607336961158048134151698197431038512696382581212344474185843003726143354823767866919078484902318281126978327056092080018093549163063376190939431376581621776673724848922622485138631050040932499323998638747273624021725367917494197252869687113222252129567580728034614903526223716333066531530793577376142642613798662142063733248123976023701676839901983337051618176018691303108448069327343774670446912929573916902314066248437126113280823141029454308678010943913406566869172434839286350386992213674447606393078286548476125955083745770306120900242510427004896639498590744567295450781051422126985941706137378139436380241415920933449157458189835287017712129991685775895677706141997597929964661191161980779434760613859807846638917399546665021560709413374784032308096407237942662997332247996353468937305932102569247036390234450867236062503929496305831018475124619324981131219743809118479648910877596563315221997185744601196796076416828214699961910829516518823547289468469073443578706475923001357850228963384875404483137592859302614755152106020382656263866534185806432796725773837621636064889018165667590063227945910201437809721893302525561834053535903992631123445598269668847633959224366696114490244987393958449469885960792167219784478501646570014821425344469248660802629149259659354337042867467393018351121299636623422346592287075104533511749285435670475808158282449983069359066799988418639245496776969612383435118774137382448291467252665561070588735146464847428391039137794062209217764014342215374083497314102463135243374553950080083304407953280190383924577213604665048420622707430082631600497597356802826234694905560584779565909339922383168261593005385405073331967879417694447816338233263256547694304922886051301512727754401955458802042088050469585706504857491314299527020760221875142895771395093353314833684666601867837129232260888595347064131098176884323339526271386067087544107998356522143764783910313943301262271830497068245756415213994828937138300716739681627239991177737170543374517693951547626880652695481207555096100987629638770470335022637391772889320902593234758614527639752880691404383132832925786392155289042656375672421770764826859127447913065091960853448221256536258717270308482930595414857481514656697717189537603186991597946279335791905712822807197794006267807207008804233137087715069979445134756576488585436840852996111583669727203228161651404781795715290499435391269099321704897327183609613176766782081011239503368043330788497915708676714796693238505781399893147072278342088387013381865794588023969511049855173390407236331524500202745478538561635611626395504919134218437635273826229804678203417599384961395911386133349606848248127496608271658011401002346781918192376107021356511346118747646423756944257758728879101700124030506092810698696529307203110960805684294088580056122112121682570551391749427834334630460909172342880830054281602393454370854266223925290625426344379349940616109311388185209542335266640603285163755680402781547549570734748858129168244637385387274999501966499969 j.val
  caps := ![cap_relativeHlawka330Band0Box0830_0,cap_relativeHlawka330Band0Box0830_1,cap_relativeHlawka330Band0Box0830_2,cap_relativeHlawka330Band0Box0830_3,cap_relativeHlawka330Band0Box0830_4,cap_relativeHlawka330Band0Box0830_5,cap_relativeHlawka330Band0Box0830_6,cap_relativeHlawka330Band0Box0830_7,cap_relativeHlawka330Band0Box0830_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0830_0 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3711208484655411105676867940997684879714469432605986582647324778117928294485410391899682564027070332947795913672299092964703708962700326804485164808872130573457120366396001090380463948938768521742057835534592174304831424782755904297220139754561665 (-523085604960522352886307/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_1 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3711090205540021262721104145243410962797234976656256803114667163250149936053953101691050807892081775133277889491680720222412327503943759597509467030488214545459757730413197139739301450102344663748407796959802743267106035588775471908839225655632001 (-1046137837277597381588457/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_2 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3709703883664336080343401305893215104416181898526731147105428069327839630224670771752222483212464915080136523543128974273364611800200526232329928142949270071977534536136197556103324623269868036232429816812630082664427258535970370070092590803046529 (-1045747092133209004712601/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_3 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3709267180812845106278554984477503195996207727164558357792025765392736455525604966677150912263911137232439961981714281602577274628900793911316772870373370015047562183118400251035852011192341609703583756551036605911531306467831847311464962892406913 (-1045623945867264736281429/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_4 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3711211506099450761711134592658191542047519142491586502114513618485359631814689075444937156934604380017927737154548267788117306926301719499414904904710869034715647476293275172897824540097630469427329307672064877764043500460464415578598409097261185 (-10461720499178937956043/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_5 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3696455346441076538503891963968899231615786785735070823224882152936654504773484298840906385966071749290030650353020827519095119493284503770419924647151237316147687100572461370444586858550086851656819840281960122907481766924280866732539516205965441 (-260503086485515713489471/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_6 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3711201712453252874107901767851752690680781008442610924401766425680767855884146300424391192328754283221620999001554415589362893750421556490049208208719939098447678332308554096681408513848457292206702794300592851133429232235337150739333619743850625 (-261542322549713225645721/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_7 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710511338537067100669676872544623545371037749764121983388490848994570348743791869742995978573340026710902449032868160586251522836066903944889864732656294794023392350712281202739640150045905371146991540531616974751068508673842113350600554976600322 (-1045974698654169939212601/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_8 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710024755811986958649674900185668314283605290281059354035794016069006341763713715926568558621210865860542959900123938242229909496373673529646395758330964620635906038882767554168048802488305278923528868057733690267466121272210347040747780197015810 (-261459378290088366488361/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_9 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710987841099704685118744962963398031259316357901121738820412521711495324473030219599985094319344584733529644410903682396451060629133189094082978203715201329765728543987475707360482776203653542581336679164076017342241565095681134780461389916102914 (-261527248441539478800861/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_10 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710527096930551175863287285744985359888720943477039482931822363029309163516008309037054737704041983067488526893004271556592956592483776587222798737640150799626080204233543702101294448956969481775551415197496281681207285539006107388367321464791298 (-522989554338879492981429/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_11 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3709927887274190637997659942137995699542377545717491516656757058889473188547427928499492374860700218597314381023743668275516292369290292538965085811967817129084737649933156958656151228879165730083138193974081927094997501500458385978319170826387586 (-1045810207920806224663029/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_12 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3709820365541459791745299050594354575498803601577667430208979056796359172156486023908374003603455005717827359851217592935957783033335578491855014716423169683466297108390821277593305368942131293584433859317248661322762019904575112443662421248401671 (-130722484871851431191109/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_13 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710312730685306279172233627877616661287363474401691914215292123841653321747654794070776156202177818688076238381116022283342650762946666938736787754046897007052635846187969209814678914276635337420768475198200096845910495147039311992278124133855362 (-65369918057168961128367/15296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_14 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710239851371309734206318555075247750441164752331192597028240109528119300663144082592607437723937512444327052161807541222240044277191306708201150956029346674206773519504067422230058823237881715042764031540525627774381101593103035865871784312815746 (-522949072779173481881643/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_15 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3708832900325971766343892365260877565534185332404639489180615865904171766244585082579669393084146396187406972839344254785317910248448431068830443587886729836170340121363279296565689172214664881886170942996120984278785910273584031654404834651758856 (-261375383114248691632539/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_16 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710492662887269177279523852752874304866673652371734182104247120974681462900391414968048600466409719705981785885808851000410130621313901622315549309177199701388879010669999077914771843131260025305668047079488579973168693353645356825806478406541570 (-261492351359699700498057/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_17 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3710172702382216289028827493499407075635501532480113991616094203570093626420876684618634580528829234052976589977513015285163963673992999750176021173617587936925163885405191108851458870196007966219780141496509172874733209376975443069683864169570567 (-32683724966263624307583/7648437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0830_18 : ReplayLeaf 152 9 := (decodeReplayLeaf 16 3708480094640451297195966790654409072195981704997306419453892833132035291392960202427375014278766473615925567895995936402335885163947207128744275415083549919907524580002754144952851473363948985516012617677168944844430688040084075928344761612853512 (-1045402081716138358108071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0830 : ChartTree 152 9 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0830_0)
            (.leaf leaf_relativeHlawka330Band0Box0830_1))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0830_2)
              (.leaf leaf_relativeHlawka330Band0Box0830_3))
            (.leaf leaf_relativeHlawka330Band0Box0830_4)))
        (.leaf leaf_relativeHlawka330Band0Box0830_5))
      (.leaf leaf_relativeHlawka330Band0Box0830_6))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0830_7)
              (.leaf leaf_relativeHlawka330Band0Box0830_8))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0830_9)
              (.leaf leaf_relativeHlawka330Band0Box0830_10)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0830_11)
              (.leaf leaf_relativeHlawka330Band0Box0830_12))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0830_13)
              (.leaf leaf_relativeHlawka330Band0Box0830_14))))
        (.leaf leaf_relativeHlawka330Band0Box0830_15))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0830_16)
          (.leaf leaf_relativeHlawka330Band0Box0830_17))
        (.leaf leaf_relativeHlawka330Band0Box0830_18)))

private def supportIndex_relativeHlawka330Band0Box0830 {n : ℕ} (start : ℕ) (h : start+n≤152)
    (j : Fin n) : Fin 152 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0830_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0830.support (supportIndex_relativeHlawka330Band0Box0830 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0830_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0830.support (supportIndex_relativeHlawka330Band0Box0830 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0830_through152 : ∀ j : Fin 24, ((model_relativeHlawka330Band0Box0830.support (supportIndex_relativeHlawka330Band0Box0830 128 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0830 : ∀ j, ((model_relativeHlawka330Band0Box0830.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0830 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0830_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0830 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0830_through128 a
    rwa [hEq] at hValid
  by_cases ht152 : j.val<152
  · let a : Fin 24 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0830 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0830_through152 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0830_0_valid : leaf_relativeHlawka330Band0Box0830_0.Valid model_relativeHlawka330Band0Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0830_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_1_valid : leaf_relativeHlawka330Band0Box0830_1.Valid model_relativeHlawka330Band0Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_2_valid : leaf_relativeHlawka330Band0Box0830_2.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0830_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_3_valid : leaf_relativeHlawka330Band0Box0830_3.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0830_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_4_valid : leaf_relativeHlawka330Band0Box0830_4.Valid model_relativeHlawka330Band0Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_5_valid : leaf_relativeHlawka330Band0Box0830_5.Valid model_relativeHlawka330Band0Box0830 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0830_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_6_valid : leaf_relativeHlawka330Band0Box0830_6.Valid model_relativeHlawka330Band0Box0830 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0830_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_7_valid : leaf_relativeHlawka330Band0Box0830_7.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0830_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_8_valid : leaf_relativeHlawka330Band0Box0830_8.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_9_valid : leaf_relativeHlawka330Band0Box0830_9.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0830_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_10_valid : leaf_relativeHlawka330Band0Box0830_10.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_11_valid : leaf_relativeHlawka330Band0Box0830_11.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0830_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_12_valid : leaf_relativeHlawka330Band0Box0830_12.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_13_valid : leaf_relativeHlawka330Band0Box0830_13.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0830_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_14_valid : leaf_relativeHlawka330Band0Box0830_14.Valid model_relativeHlawka330Band0Box0830 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0830_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_15_valid : leaf_relativeHlawka330Band0Box0830_15.Valid model_relativeHlawka330Band0Box0830 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0830_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_16_valid : leaf_relativeHlawka330Band0Box0830_16.Valid model_relativeHlawka330Band0Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0830_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_17_valid : leaf_relativeHlawka330Band0Box0830_17.Valid model_relativeHlawka330Band0Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0830_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0830_18_valid : leaf_relativeHlawka330Band0Box0830_18.Valid model_relativeHlawka330Band0Box0830 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0830) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0830_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0830 : tree_relativeHlawka330Band0Box0830.Valid model_relativeHlawka330Band0Box0830 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0830_0_valid,leaf_relativeHlawka330Band0Box0830_1_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0830_2_valid,leaf_relativeHlawka330Band0Box0830_3_valid⟩,leaf_relativeHlawka330Band0Box0830_4_valid⟩⟩,leaf_relativeHlawka330Band0Box0830_5_valid⟩,leaf_relativeHlawka330Band0Box0830_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0830_7_valid,leaf_relativeHlawka330Band0Box0830_8_valid⟩,⟨leaf_relativeHlawka330Band0Box0830_9_valid,leaf_relativeHlawka330Band0Box0830_10_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0830_11_valid,leaf_relativeHlawka330Band0Box0830_12_valid⟩,⟨leaf_relativeHlawka330Band0Box0830_13_valid,leaf_relativeHlawka330Band0Box0830_14_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0830_15_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0830_16_valid,leaf_relativeHlawka330Band0Box0830_17_valid⟩,leaf_relativeHlawka330Band0Box0830_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0830 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0830.orders model_relativeHlawka330Band0Box0830.signs := by
    simpa only [model_relativeHlawka330Band0Box0830,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0830.orders model_relativeHlawka330Band0Box0830.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0830.orders model_relativeHlawka330Band0Box0830.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0830.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0830_0_valid
    · exact cap_relativeHlawka330Band0Box0830_1_valid
    · exact cap_relativeHlawka330Band0Box0830_2_valid
    · exact cap_relativeHlawka330Band0Box0830_3_valid
    · exact cap_relativeHlawka330Band0Box0830_4_valid
    · exact cap_relativeHlawka330Band0Box0830_5_valid
    · exact cap_relativeHlawka330Band0Box0830_6_valid
    · exact cap_relativeHlawka330Band0Box0830_7_valid
    · exact cap_relativeHlawka330Band0Box0830_8_valid
  have hExtra : model_relativeHlawka330Band0Box0830.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0830.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0830,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0830.signs i (model_relativeHlawka330Band0Box0830.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0830 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0830,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0830 valid_relativeHlawka330Band0Box0830
private def model_relativeHlawka330Band0Box0831 : ChartReplay 64 66 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n64 (by decide) (107/75:ℚ) 23734896061349586257458727219563522388151660351263529948343092121705580583041264417013553640815212919545489406474105176383448412825809939083824740571074063102131835102224516648587498202438476045591886235895003399727844046273482453221345104320705460180319901430246935808802825083508929704036820225401076566766450093327779631703970490789834231472460038207582595532596428592319313745480792795650867675123323779738105698828879302684062157372945292313977475668191683000962403250254217025931143433978904421168418797026710793304161622201287052975334061734782689128630134244127713032637458844304743655551337753282861552801500636044712002578304780435341484339033820928788475399389291836371652616327252786709908840516657259755910524395162180732216667008305387530214126442714490699481768717436865181603200261447143659362301639072779965775074282136158906120933779572958535498252304403618078920157593589543935214345793228562251640461515514795728611703433951959683834047064996647488374158400510043097809345286652540277063904438828075162044384611485506704548782130870860222602342948875313817445447790301790682838726201561415035138813887879503198168463665309159872095288169820493990943222087000781323247107793864176458293960662193515057436949080111133144063717835479831765470982640510539578843876997822096105868247451842141710586792226028001685338353276927887378772802418437656197171984853817808687952348256888468180133232254010271748692991519243828988664061174475852358119558097271753508921245593942600072312192067893889836438623943613619426775909146498203774214588331477819332027769182350465119088551387566789256209638233670019757778736720202773340598723119709421422116271280726433128766566404550460310159613548947458488743 j.val
  caps := ![cap_relativeHlawka330Band0Box0830_0,cap_relativeHlawka330Band0Box0830_4,cap_relativeHlawka330Band0Box0830_8,cap_relativeHlawka330Band0Box0830_6,cap_relativeHlawka330Band0Box0830_5,cap_relativeHlawka330Band0Box0830_1,cap_relativeHlawka330Band0Box0830_2,cap_relativeHlawka330Band0Box0830_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0831_0 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3710516964674244832883003108013501354612644423970861239179687234598804770865716385613359447512141196732509540881335396671142905050487872541544527860943384926006696079448096240410841354685822550463348489509871821348903997760813420758925770971373824 (-522988133078197897862163/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_1 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3698678399940362867639484903022528897977208648630060052699906043617330633818674208756517554791555276413377504246470284448188696220025279801173924413970219166968826870266954914634758957801048668685576552702927682983599862788492733636373395022688384 (-1042639027301262766727241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_2 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3708823002492048511806897184448471718678394219562348263082740088073571833654975010035914031620089641503247874415365862076208278109614614451650991695349765214511082092638846382816428011484392637224653979236616532740372113362530845827580790513557763 (-1045498730674613839877241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_3 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3711094789799943874159573540288580304644802112627615313482356256160136039018716182871275147603518845590921983602666131231920458716192508334114119347896039397621526711308968317398234822161159162374522653887981208231679996646370054125329078021218560 (-261534791549779267095507/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_4 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3710079897165715121804086257234329766352510246639653253413388412130843203024649701034766654690629744284775808757086435225223504664413400162353242954375817826178519785019429182387073665440615215874787786540572560644464695515129311202219281016381696 (-10458530461329947826543/2447500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_5 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3711211401911725392006227504589381591495172520833608686260402367366995401663993435708949664366955371562527705840547617970071955076972304604002583041758156334490812297248323065517340882875765913290460217556457846336048493916762738901245043431137536 (-1046172010066715477214741/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_6 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3710751152634268412984213473733175415128725240213873206133915257008337575945410183070141265665702576562935307687549324960594582779444909815088338689445239591366071217920439467146880113811447683595965249058382429653782516528258911796764997581328512 (-261510565460372235307539/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_7 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3710817728590871363543205785295067951025768861589445604765208161194196760462578912960618021565591132327695558475332591095133915615651900881833214569464354933700971776487883604754818891364769837648151894502549891478881689458756772073575232337830149 (-261515257871774953329093/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_8 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3708637287871320466228955072684567282974617079639905843404919592361105714886028670977963309015320681385651107426637280333337917485858174557194443905839181769802810311974615251760396349432779334724717602692631716267748990702807232568017778034057344 (-522723194227664775012893/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_9 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3711137532814336130260457443249328938818039694804012053267457565097570276109388689105556419277726392770835404074979409908961584521208800867331534571980929349355172813380991179172795139816577575238825184589363559547173282197451478473694185757303041 (-1046151203165220809335799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0831_10 : ReplayLeaf 66 8 := (decodeReplayLeaf 16 3710377144746605315120303970788119686212655310301335658627329940380833890510095390639814215676170270408317770417844592722111862112177260520495228949225868955316564395618942682683277722673585538136611413746360824294529214606410353380026326035009666 (-1045936851440448846808071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0831 : ChartTree 66 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0831_0)
        (.leaf leaf_relativeHlawka330Band0Box0831_1))
      (.leaf leaf_relativeHlawka330Band0Box0831_2))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0831_3)
            (.leaf leaf_relativeHlawka330Band0Box0831_4))
          (.leaf leaf_relativeHlawka330Band0Box0831_5))
        (.leaf leaf_relativeHlawka330Band0Box0831_6))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0831_7)
            (.leaf leaf_relativeHlawka330Band0Box0831_8))
          (.leaf leaf_relativeHlawka330Band0Box0831_9))
        (.leaf leaf_relativeHlawka330Band0Box0831_10)))

private def supportIndex_relativeHlawka330Band0Box0831 {n : ℕ} (start : ℕ) (h : start+n≤66)
    (j : Fin n) : Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0831_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0831.support (supportIndex_relativeHlawka330Band0Box0831 0 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0831_through66 : ∀ j : Fin 2, ((model_relativeHlawka330Band0Box0831.support (supportIndex_relativeHlawka330Band0Box0831 64 (by decide) j)).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0831 : ∀ j, ((model_relativeHlawka330Band0Box0831.support j).witness).Valid supportGridRelative107d32n64 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0831 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0831_through64 a
    rwa [hEq] at hValid
  by_cases ht66 : j.val<66
  · let a : Fin 2 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0831 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0831_through66 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0831_0_valid : leaf_relativeHlawka330Band0Box0831_0.Valid model_relativeHlawka330Band0Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0831_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_1_valid : leaf_relativeHlawka330Band0Box0831_1.Valid model_relativeHlawka330Band0Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0831_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_2_valid : leaf_relativeHlawka330Band0Box0831_2.Valid model_relativeHlawka330Band0Box0831 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0831_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_3_valid : leaf_relativeHlawka330Band0Box0831_3.Valid model_relativeHlawka330Band0Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0831_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_4_valid : leaf_relativeHlawka330Band0Box0831_4.Valid model_relativeHlawka330Band0Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0831_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_5_valid : leaf_relativeHlawka330Band0Box0831_5.Valid model_relativeHlawka330Band0Box0831 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0831_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_6_valid : leaf_relativeHlawka330Band0Box0831_6.Valid model_relativeHlawka330Band0Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0831_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_7_valid : leaf_relativeHlawka330Band0Box0831_7.Valid model_relativeHlawka330Band0Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0831_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_8_valid : leaf_relativeHlawka330Band0Box0831_8.Valid model_relativeHlawka330Band0Box0831 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0831_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_9_valid : leaf_relativeHlawka330Band0Box0831_9.Valid model_relativeHlawka330Band0Box0831 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0831_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0831_10_valid : leaf_relativeHlawka330Band0Box0831_10.Valid model_relativeHlawka330Band0Box0831 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0831) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0831_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0831 : tree_relativeHlawka330Band0Box0831.Valid model_relativeHlawka330Band0Box0831 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0831_0_valid,leaf_relativeHlawka330Band0Box0831_1_valid⟩,leaf_relativeHlawka330Band0Box0831_2_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0831_3_valid,leaf_relativeHlawka330Band0Box0831_4_valid⟩,leaf_relativeHlawka330Band0Box0831_5_valid⟩,leaf_relativeHlawka330Band0Box0831_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0831_7_valid,leaf_relativeHlawka330Band0Box0831_8_valid⟩,leaf_relativeHlawka330Band0Box0831_9_valid⟩,leaf_relativeHlawka330Band0Box0831_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0831 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0831.orders model_relativeHlawka330Band0Box0831.signs := by
    simpa only [model_relativeHlawka330Band0Box0831,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0831.orders model_relativeHlawka330Band0Box0831.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0831.orders model_relativeHlawka330Band0Box0831.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0831.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0830_0_valid
    · exact cap_relativeHlawka330Band0Box0830_4_valid
    · exact cap_relativeHlawka330Band0Box0830_8_valid
    · exact cap_relativeHlawka330Band0Box0830_6_valid
    · exact cap_relativeHlawka330Band0Box0830_5_valid
    · exact cap_relativeHlawka330Band0Box0830_1_valid
    · exact cap_relativeHlawka330Band0Box0830_2_valid
    · exact cap_relativeHlawka330Band0Box0830_7_valid
  have hExtra : model_relativeHlawka330Band0Box0831.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0831.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0831,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0831.signs i (model_relativeHlawka330Band0Box0831.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0831 p (267/80 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n64,support_relativeHlawka330Band0Box0831,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0831 valid_relativeHlawka330Band0Box0831
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(107/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0830 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0831 p ha hb X h he ht

#print axioms solution
