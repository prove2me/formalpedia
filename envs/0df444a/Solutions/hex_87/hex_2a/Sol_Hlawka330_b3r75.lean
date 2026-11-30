-- Prove2me | solution 1 for Hlawka330.b3r75
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:44.306172+00:00
-- url     : https://prove2.me/submissions/098877bf-72c7-4eed-84bc-02fd874d1c82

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

def gridExponentsRelative559d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219590313071, 10219590313074), (10440539568317, 10440539568320), (10662835393859, 10662835393862),
  (10886465714001, 10886465714004), (11111418737878, 11111418737881), (11337682948691, 11337682948694), (11565247093500, 11565247093503),
  (11794100173540, 11794100173543), (12024231435016, 12024231435019), (12255630360355, 12255630360358), (12488286659893, 12488286659896),
  (12722190263945, 12722190263948), (12957331315268, 12957331315271), (13193700161871, 13193700161874), (13431287350154, 13431287350157),
  (13670083618365, 13670083618368), (13910079890352, 13910079890355), (14151267269592, 14151267269595), (14393637033483, 14393637033486),
  (14637180627884, 14637180627887), (14881889661888, 14881889661891), (15127755902822, 15127755902825), (15374771271452, 15374771271455),
  (15622927837388, 15622927837391), (15872217814674, 15872217814677), (16122633557569, 16122633557572), (16374167556480, 16374167556483),
  (16626812434067, 16626812434070), (16880560941503, 16880560941506), (17135405954868, 17135405954871), (17391340471690, 17391340471693),
  (17648357607617, 17648357607620), (17906450593212, 17906450593215), (18165612770863, 18165612770866), (18425837591816, 18425837591819),
  (18687118613312, 18687118613315), (18949449495819, 18949449495822), (19212824000378, 19212824000381), (19477235986033, 19477235986036),
  (19742679407351, 19742679407354), (20009148312031, 20009148312034), (20276636838596, 20276636838599), (20545139214160, 20545139214163),
  (20814649752273, 20814649752276), (21085162850834, 21085162850837), (21356672990080, 21356672990083), (21629174730635, 21629174730638),
  (21902662711626, 21902662711629), (22177131648853, 22177131648856), (22452576333027, 22452576333030), (22728991628060, 22728991628063),
  (23006372469402, 23006372469405), (23284713862442, 23284713862445), (23564010880944, 23564010880947), (23844258665548, 23844258665551),
  (24125452422297, 24125452422300), (24407587421225, 24407587421228), (24690658994978, 24690658994981), (24974662537477, 24974662537480),
  (25259593502621, 25259593502624), (25545447403031, 25545447403034), (25832219808821, 25832219808824), (26119906346418, 26119906346421),
  (26408502697399, 26408502697402)
]

def supportGridRelative559d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative559d160n64[i.val]!⟩

theorem supportGridValidRelative559d160n64 : supportGridRelative559d160n64.Valid (559/399:ℚ) (559/399:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0750_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_0_valid : cap_relativeHlawka330Band3Box0750_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_1_valid : cap_relativeHlawka330Band3Box0750_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_2_valid : cap_relativeHlawka330Band3Box0750_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_2) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_3_valid : cap_relativeHlawka330Band3Box0750_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_4_valid : cap_relativeHlawka330Band3Box0750_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_5_valid : cap_relativeHlawka330Band3Box0750_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_5) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_6_valid : cap_relativeHlawka330Band3Box0750_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_6) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0750_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0750_7_valid : cap_relativeHlawka330Band3Box0750_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0750_7) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0750 : ChartReplay 64 122 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative559d160n64 (by decide) (559/399:ℚ) 137645503966183774944191537345128248919618855500421044946227757352836034198720968867762007228870557854571924890462288904179171242596033093077903616674445744472500229053788206358860995666073479907747426905013753572838096428053076147343105512787646076030964436044992745604934511694006626237976698579254445421644978782318305326726520822895950451722793475028095910841899115483608293689119853543875958772715068041044081405543263076022320154894708219773468657782995188093710242692784143617682161137438628973621852433066998938517892355914084469991769545468178692969501723821885437866046400327254792727280784294894109106619660972421506739284631646928967680072841034497783216560055939578866749016885640997515071262375350396660580233698049609072671020978062881554654932767436286800787682955957912259202642942227721473904186216547254874271984698803090123057227356547115443833878182164659231656256398293207268464050614783213769096626855325615563753966299239289030962422455857122442822304244342357268648760015944302068991880379659196586074983491824933409576051053707322487242793980092078167947548306146156316373983655355962825855287725984115653712902960951031793027845203091440389510113813438854144524904550473468918645265029985817690236952374511797088266518922146130827690091294155554725098512890406324259387849775724483181784677140339849880702120993096501726349130578369896045342516434404236981269770864808103073253449800385722532910948133013187403990720977652157758991399033220406725271657551449903016070188248033523037540451761902426792813763883330693250981153824323876030099692187491981669147637798232681415152990886003353985451958939550435731213252736541779084033774570247650126451905337967544918493529414514467509695716839821855492045448782500171733125646242209392736558610763101915978395881874387726663508631367315424532538775851199259082927040753397084353980835385596947671318438319168215361389032491861445211331970729093943533686364059512756125968660521883162533998020732073796313479481433306788379448904631792574697959919616372205277137069570575529118719759938340603937430859847412206182193053002266552531666558490443720874926269328640710754275527941191822044780324737448733187144933280894134828560865055636139476125472573842741871706439044678939946301721283577511734912032673487016716391376771331905987743356124028219357353546088972442186180646767463566831042467746331646267995683702066683932826410359623185463998791529396876159311495822121091956600065681053771414315068766525816508778411204428125911185712441401097623609271527564904614499811268733962247143176345661486366671807662308015142018979374353681076479749229238163901063890637662129625140053714091068519726181460568935191226848218911574615871032280254593052700357091240201824358500951971798572228288685740309821238082511794099795884694770275970602017731300313122374756515736720826576967309459778549371768670305792658027888037562997026779130961601313898794695037685449836839043916415466518288533349187941412228894268868944509658441932286455358250545478017461794363132236114035436717880481178993845760279954573211820534030947302028145231551245090917829631472635913945656000881936060299332556152956729939 j.val
  caps := ![cap_relativeHlawka330Band3Box0750_0,cap_relativeHlawka330Band3Box0750_1,cap_relativeHlawka330Band3Box0750_2,cap_relativeHlawka330Band3Box0750_3,cap_relativeHlawka330Band3Box0750_4,cap_relativeHlawka330Band3Box0750_5,cap_relativeHlawka330Band3Box0750_6,cap_relativeHlawka330Band3Box0750_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0750_0 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3998866288679740170997245894337655999139124675891436385999617628316116433973528811328775678593053974710681474567793629810650229894362172443338897241382705762841798174202672701176663981450453800291447537619157008973054130955446286538292050193965185 (-32839089609909488739017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_1 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3998968835448577366972404185795485665043369805738435917256295114809072002014062749152131606166594161272209971256488285021945514100217061653862094746316118027867424561532516193402019740969403748135468788761104597760520264206709691932680794155151489 (-32839932240481775757983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_2 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999098080322076565556060877716698432508249978889289706996403245805049535400860642798312298351087019323984248666161710684194206422431799760251211955313392888897437231397616947566818217533886438976654251104040461131798257166718462031416869022744705 (-164204968293655066825471/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_3 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999262228083623360761754964046873612039773527819486142032266119208793242837417365129532715448887411565130101217057310624076236315355653686023201615689123854597562876469263997651866657130013655078014680852558476926015139936652863044265120807465089 (-32842341426224037174983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_4 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999290567144963349677410227683958448346570095532203821538257096583549227661695053605170158377356638893845727264040509555786874002469203950246629635534117094541371013379291862897934324742132916667315657728496649872157969747887455782205656910172289 (-32842573929660281383949/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_5 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3994275308648839781731812872489796241523936511754736715529007457970879876862017675992359414799857625379806130238954807375864977500892731974178736187984075436134491859437897973467304772719612218680633126490886580831314381002444190923326956454518913 (-32801388284456271045017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_6 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 4000263784688987199000876363192655786118712338660306458815265250835025593520243777319735233539064474046450419563815663270826613699280865126414967460983208755810049461647519523184262343743640116226979957492132958700880610946537726540316757645680898 (-164252833852688408080471/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_7 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999396317686359573119433933921487573753235288038234581044630029531930309144699242078251296782647390011048915634485694911064388179992533249812321340838577325352451734430468975407623973401391376868456037259621669514061012406191423952699409706344706 (-164217212908027812840217/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_8 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999254387957278636581385259453108561664009505680870361104646469763621582871574614391036891943585953303180164743146829177830270767166773492807663726244120447563863422462015467626896656451884755332726522813327206319822897590676563502296281208938754 (-164211384797437287310507/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_9 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 4000217968136692351504193995253272289672779910368754876840482254127279903743704797810527298684231162229913984063853780657813532639294274992346634657835358787025424408540120477489361800729860894588661005667475270308849506910776190012593792153116934 (-32850189341425662720017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_10 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999118188553100607504941878116110268400214545717168339100167386894796613130021806474884535052092276145862430512443525989237662570128057444260474339948770738137664290979328532497920274013849107470600225864314454482188115867789334461331324879917186 (-82102895766765814848041/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_11 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999185129166743501104051181672127226182425935258942526389272023321378699395482346287861521021123949803876219667358845001214403509683375782035947734772589964338422748777237864467036258910695408010192439611046681562448485626160838005583099317018886 (-164208540340258332154831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_12 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3999703827758213682163927107657271562444457723577769737364732186156841421703955184754705535089471466286038610145218605110975791377823921014318595015949311267504988605173313038394054333044869324145295605871300353120988219044110139954979888989036807 (-16422983681125715853517/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_13 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3998944820177845959464797349944090996713058423999003201125760979094897331012950950999407139254806570209774171923032849150826033576012294369529833594133912832119510119004182210069761101407394262712901175587550569404737210037266304985305904702382338 (-32839734890363492799017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_14 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3998957661315015256007187289601193612030610467453425405894663015343419770668930659946276910554631863666832316079787427508685654303621841420938937412818019124362958915878316024813663852824990948221530595979077250872466382125468261655359584871735558 (-82099599773296020085649/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0750_15 : ReplayLeaf 122 8 := (decodeReplayLeaf 16 3997744343157545007457224842854715216715256044168113578518179701684667919634307249883112170202508834558945136814733309522663142528840581317763208978283810147187496162831226412917224831005020312017568155939634127748792885154891668279362417204486407 (-32829876025167488113949/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0750 : ChartTree 122 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0750_0)
            (.leaf leaf_relativeHlawka330Band3Box0750_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0750_2)
            (.leaf leaf_relativeHlawka330Band3Box0750_3)))
        (.leaf leaf_relativeHlawka330Band3Box0750_4))
      (.leaf leaf_relativeHlawka330Band3Box0750_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0750_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0750_7)
              (.leaf leaf_relativeHlawka330Band3Box0750_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0750_9)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0750_10)
              (.leaf leaf_relativeHlawka330Band3Box0750_11))))
        (.leaf leaf_relativeHlawka330Band3Box0750_12))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0750_13)
          (.leaf leaf_relativeHlawka330Band3Box0750_14))
        (.leaf leaf_relativeHlawka330Band3Box0750_15)))

private def supportIndex_relativeHlawka330Band3Box0750 {n : ℕ} (start : ℕ) (h : start+n≤122)
    (j : Fin n) : Fin 122 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0750_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0750.support (supportIndex_relativeHlawka330Band3Box0750 0 (by decide) j)).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0750_through122 : ∀ j : Fin 58, ((model_relativeHlawka330Band3Box0750.support (supportIndex_relativeHlawka330Band3Box0750 64 (by decide) j)).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0750 : ∀ j, ((model_relativeHlawka330Band3Box0750.support j).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0750 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0750_through64 a
    rwa [hEq] at hValid
  by_cases ht122 : j.val<122
  · let a : Fin 58 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0750 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0750_through122 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0750_0_valid : leaf_relativeHlawka330Band3Box0750_0.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0750_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_1_valid : leaf_relativeHlawka330Band3Box0750_1.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0750_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_2_valid : leaf_relativeHlawka330Band3Box0750_2.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0750_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_3_valid : leaf_relativeHlawka330Band3Box0750_3.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0750_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_4_valid : leaf_relativeHlawka330Band3Box0750_4.Valid model_relativeHlawka330Band3Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0750_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_5_valid : leaf_relativeHlawka330Band3Box0750_5.Valid model_relativeHlawka330Band3Box0750 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0750_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_6_valid : leaf_relativeHlawka330Band3Box0750_6.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0750_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_7_valid : leaf_relativeHlawka330Band3Box0750_7.Valid model_relativeHlawka330Band3Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0750_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_8_valid : leaf_relativeHlawka330Band3Box0750_8.Valid model_relativeHlawka330Band3Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0750_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_9_valid : leaf_relativeHlawka330Band3Box0750_9.Valid model_relativeHlawka330Band3Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0750_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_10_valid : leaf_relativeHlawka330Band3Box0750_10.Valid model_relativeHlawka330Band3Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0750_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_11_valid : leaf_relativeHlawka330Band3Box0750_11.Valid model_relativeHlawka330Band3Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0750_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_12_valid : leaf_relativeHlawka330Band3Box0750_12.Valid model_relativeHlawka330Band3Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0750_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_13_valid : leaf_relativeHlawka330Band3Box0750_13.Valid model_relativeHlawka330Band3Box0750 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0750_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_14_valid : leaf_relativeHlawka330Band3Box0750_14.Valid model_relativeHlawka330Band3Box0750 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0750_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0750_15_valid : leaf_relativeHlawka330Band3Box0750_15.Valid model_relativeHlawka330Band3Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0750_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0750 : tree_relativeHlawka330Band3Box0750.Valid model_relativeHlawka330Band3Box0750 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0750_0_valid,leaf_relativeHlawka330Band3Box0750_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0750_2_valid,leaf_relativeHlawka330Band3Box0750_3_valid⟩⟩,leaf_relativeHlawka330Band3Box0750_4_valid⟩,leaf_relativeHlawka330Band3Box0750_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0750_6_valid,⟨leaf_relativeHlawka330Band3Box0750_7_valid,leaf_relativeHlawka330Band3Box0750_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0750_9_valid,⟨leaf_relativeHlawka330Band3Box0750_10_valid,leaf_relativeHlawka330Band3Box0750_11_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0750_12_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0750_13_valid,leaf_relativeHlawka330Band3Box0750_14_valid⟩,leaf_relativeHlawka330Band3Box0750_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0750 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(559/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0750.orders model_relativeHlawka330Band3Box0750.signs := by
    simpa only [model_relativeHlawka330Band3Box0750,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0750.orders model_relativeHlawka330Band3Box0750.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0750.orders model_relativeHlawka330Band3Box0750.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0750.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0750_0_valid
    · exact cap_relativeHlawka330Band3Box0750_1_valid
    · exact cap_relativeHlawka330Band3Box0750_2_valid
    · exact cap_relativeHlawka330Band3Box0750_3_valid
    · exact cap_relativeHlawka330Band3Box0750_4_valid
    · exact cap_relativeHlawka330Band3Box0750_5_valid
    · exact cap_relativeHlawka330Band3Box0750_6_valid
    · exact cap_relativeHlawka330Band3Box0750_7_valid
  have hExtra : model_relativeHlawka330Band3Box0750.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0750.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0750,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0750.signs i (model_relativeHlawka330Band3Box0750.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0750 p (279/80 : ℝ) (559/160:ℚ) (559/399:ℚ) supportGridRelative559d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative559d160n64,support_relativeHlawka330Band3Box0750,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0750 valid_relativeHlawka330Band3Box0750
private def cap_relativeHlawka330Band3Box0751_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0751_4_valid : cap_relativeHlawka330Band3Box0751_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0751_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0751_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(14487/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0751_5_valid : cap_relativeHlawka330Band3Box0751_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0751_5) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(157968891/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0751_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9989397256691/10000000000000:ℚ),(15793/1562500:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0751_6_valid : cap_relativeHlawka330Band3Box0751_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0751_6) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(29146870831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29146870831/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0751_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9979667106691/10000000000000:ℚ),(206961/12500000:ℚ),(147963/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0751_7_valid : cap_relativeHlawka330Band3Box0751_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0751_7) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0751_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996520938243/1000000000000:ℚ),(575193/25000000:ℚ),(32439/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0751_8_valid : cap_relativeHlawka330Band3Box0751_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0751_8) (p:=(279/80:ℚ)) (caps:=![⟨(29146870831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29146870831/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0751 : ChartReplay 64 102 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative559d160n64 (by decide) (559/399:ℚ) 1164212479908049111121413210981659854344558063715661154299245279608999476939061855569350845266870681553720443518824139097206452706080791422851932683165489847898687876394915584697610523590934982068868351073084352959308882533642334269160956086695928748555379877532856586547562976473876512828611550312123637445737344482672759330645307734818831799934565048892247518498832238949393705714955338492097031058772540690785014041121023633062951278543397833642977789125264348672169888861534660698502652829412222805244773621826797146664814175728453960426641261158409863476610757372732668396596694590027132946061411530163544502615119563062555821581243323140700057055169405864659368743867159596313149044796623295528340865600654221751627927915263680527157548053646978802800704744689211740233130195757423688440290453593961748579808102031203313665767317163215311304183998967168331558305794808970112994152134250643008675221670589407479534678770038551637314977727768191258593437013205248121864818058817644765945443111224389599027358552500685249705069098416694620625439045423493793558516937939666372054834691158387189223626640152269791656456769582481187140893930209069236337235340545382896739368424842316360128478383678043445793635638819236055956952873816748209751131914536663452582013926174048331400817236318215323312511211297094906666628331084837904318448163726222451055352041137596307311593209916758132437556126731868603093165395833604364497912012048180659137685103704128461876894338810778413154388017534734031178383755622877693747625624067526902975331264814318211137054362445174936226349529418169301665018639618495747161810365816081037780196967198310113139931356920608602462658460005136481744447641097753115769174986128297061102384818665301288360849770916687610223282175011180888910308000166915934573870765258999383599570812585805617680650877134386760900939702909388495609336299272663056822152680589967387452703472262148038722891945524203614649157898284415832424110591837589239516300747862046071867455437903965272532558283954154506041601496937111071551835483401012644113094541992803428209829885055950723661324926984247912210010545966942775893571868828169236045551311951580079089756827309076462649574551784687156002516875817867212886239827882526354063745379531796699019330356967037055846522148649919286652352338346528908259994181492464182008884838403883254318511303159761473091335551118840702992446029065916922012965936532538059471406500151721251190500361668355656608125757307569380055247871795414350032208240651031858572055623477389399253381425932743435497332427305131118100814563666931004712734967370964904100843440806375998820067929039701682194058053137973 j.val
  caps := ![cap_relativeHlawka330Band3Box0750_5,cap_relativeHlawka330Band3Box0750_0,cap_relativeHlawka330Band3Box0750_1,cap_relativeHlawka330Band3Box0750_2,cap_relativeHlawka330Band3Box0751_4,cap_relativeHlawka330Band3Box0751_5,cap_relativeHlawka330Band3Box0751_6,cap_relativeHlawka330Band3Box0751_7,cap_relativeHlawka330Band3Box0751_8,cap_relativeHlawka330Band3Box0750_6,cap_relativeHlawka330Band3Box0750_7,cap_relativeHlawka330Band3Box0750_4,cap_relativeHlawka330Band3Box0750_3]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0751_0 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 4000282095681746357438383922694664907407929827749455798250818833345284987224108815040877885915952866948215469306386449662861741564047163319335195695172066445901789938514747333299332221326021809368066476732041581023429013791986312193701865236553984 (-32850716596490161560983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_1 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999847841241805297650124390021191504026360231652177107094123553633768233506711867980352610649236525578501187269570339509671545485456755690050625254125867946421438701018530279384314342956561500278101030706704582065703737298009186406150624835100930 (-16423575429497368814389/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_2 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3995302208918434811571907503283672525435920266147878390302590074587013880352450471511390382634240220689448592726069741296939620968970338244849649207533050910709144194515540761900306207192054696496419184598837334786832209952435120254631295999721602 (-82024552379619223232307/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_3 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999903555628023513874701386878336753621642979258175237354559627002014794646629287739420333325893114810168202294367290671170038285993614007482047614971543567990722033078396179409096541263756097811447420973235464393178833474061823249825389453861122 (-82119020667963088932307/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_4 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 4000198146421913449107584102292736293003411716213555859180412869026881169989952212905314157890643315807762342537567760601665603896702867995723766720072581053086878297239910792956747931766633865571642912296620399719162856701846161342726548245012738 (-82125067925706702349807/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_5 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999007593282468429362042665719402748657784312451539588963580897400172680629466123355247822447390713286944547284648818989237524376340776386229533254927007949904976516044465549916353274027956283865786152339883030660191732921241764081087940730642690 (-164201251950809271690169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_6 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3996763936660461232328105426952904750265964673299557123244685058602399381029328546119528885705088784770956692939467492857002757337292867051140984103134795734327321759065479543056866914155386823412341880102934095015195751903103999241519307055685762 (-16410912513811358569/3565000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_7 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999584689094089056586333941304355154660057513479409755577098252045935186103181512893181180616203691062220438480150877313457924635254167423470543584121769043098755612962154895014095432169277457559954135946486606302973644415429247025726491048632577 (-41056236514544062569117/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_8 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 4000035170772278765905790853313586020427681149904053860361949170632215361157487380021643998914738171340020156610189399327170969798669050756369056020853262110621071984953086338250156628201720790938170283875635301219567005956646798074201494968688897 (-32848688307081835409/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_9 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999886390700244775856952845840926298501108124455573224421456730273648945641856540942064337555251035871957614810522951907696992079876341711005050567930846152565968584148944671570555933891630657420537054678308905411427764492691137143453279087374464 (-32847466841429615829983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_10 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3998845320899980043657975822949913571856643938923593275821944724967168674228600123219804021562074954185763841210639754750820035976945441240544317420840158533741709262385835650839343251714573296108484946569491258851404356793959786703302463826235520 (-32838917823084065041983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_11 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999089615069379025637354992129802477958674115473502270315426674435230049242590757631621531183257685567685080015024566541275133076596314815630739000100003011170463637348867249144286550351850309563716378908667295175421752629888700780625869490184449 (-41051154574987911731271/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_12 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3999739616241927422285843366069263056396684357953884184974999055020955158842593009650300404958919363648345063403623296685410295377912709972607602552679127224937884469306039735444526089145608181360582418472195720152826284471654758035527425975214337 (-164231309977895012935169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_13 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 4000174365573565444887871386692947170723913578155764750877255041235428584134729318391580861229680076756386619017041546946457883289049156038154648821843376632353255259421974678951271200831210997408469159516473910979281802902059803690624720580993281 (-41062290473305067449117/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0751_14 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 4000306501656447801622426900591239578435726019054468546763615447085888886333589212625171486111840873009121696031920289053744170778400001249948046533005245510564440018667230078084910253878185468436546102002108922147849653889858418404007537106477184 (-32850916655401817287983/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0751 : ChartTree 102 13 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0751_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0751_1)
              (.leaf leaf_relativeHlawka330Band3Box0751_2))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0751_3)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0751_4)
                  (.leaf leaf_relativeHlawka330Band3Box0751_5)))
              (.leaf leaf_relativeHlawka330Band3Box0751_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0751_7)
            (.leaf leaf_relativeHlawka330Band3Box0751_8)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0751_9)
          (.leaf leaf_relativeHlawka330Band3Box0751_10)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0751_11)
            (.leaf leaf_relativeHlawka330Band3Box0751_12))
          (.leaf leaf_relativeHlawka330Band3Box0751_13))
        (.leaf leaf_relativeHlawka330Band3Box0751_14)))

private def supportIndex_relativeHlawka330Band3Box0751 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0751_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0751.support (supportIndex_relativeHlawka330Band3Box0751 0 (by decide) j)).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0751_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band3Box0751.support (supportIndex_relativeHlawka330Band3Box0751 64 (by decide) j)).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0751 : ∀ j, ((model_relativeHlawka330Band3Box0751.support j).witness).Valid supportGridRelative559d160n64 (559/399:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0751 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0751_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0751 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0751_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0751_0_valid : leaf_relativeHlawka330Band3Box0751_0.Valid model_relativeHlawka330Band3Box0751 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0751_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_1_valid : leaf_relativeHlawka330Band3Box0751_1.Valid model_relativeHlawka330Band3Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0751_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_2_valid : leaf_relativeHlawka330Band3Box0751_2.Valid model_relativeHlawka330Band3Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0751_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_3_valid : leaf_relativeHlawka330Band3Box0751_3.Valid model_relativeHlawka330Band3Box0751 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0751_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_4_valid : leaf_relativeHlawka330Band3Box0751_4.Valid model_relativeHlawka330Band3Box0751 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0751_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_5_valid : leaf_relativeHlawka330Band3Box0751_5.Valid model_relativeHlawka330Band3Box0751 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0751_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_6_valid : leaf_relativeHlawka330Band3Box0751_6.Valid model_relativeHlawka330Band3Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0751_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_7_valid : leaf_relativeHlawka330Band3Box0751_7.Valid model_relativeHlawka330Band3Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0751_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_8_valid : leaf_relativeHlawka330Band3Box0751_8.Valid model_relativeHlawka330Band3Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0751_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_9_valid : leaf_relativeHlawka330Band3Box0751_9.Valid model_relativeHlawka330Band3Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0751_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_10_valid : leaf_relativeHlawka330Band3Box0751_10.Valid model_relativeHlawka330Band3Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0751_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_11_valid : leaf_relativeHlawka330Band3Box0751_11.Valid model_relativeHlawka330Band3Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0751_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_12_valid : leaf_relativeHlawka330Band3Box0751_12.Valid model_relativeHlawka330Band3Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0751_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_13_valid : leaf_relativeHlawka330Band3Box0751_13.Valid model_relativeHlawka330Band3Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0751_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0751_14_valid : leaf_relativeHlawka330Band3Box0751_14.Valid model_relativeHlawka330Band3Box0751 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0751) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0751_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0751 : tree_relativeHlawka330Band3Box0751.Valid model_relativeHlawka330Band3Box0751 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0751_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0751_1_valid,leaf_relativeHlawka330Band3Box0751_2_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0751_3_valid,⟨leaf_relativeHlawka330Band3Box0751_4_valid,leaf_relativeHlawka330Band3Box0751_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0751_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0751_7_valid,leaf_relativeHlawka330Band3Box0751_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0751_9_valid,leaf_relativeHlawka330Band3Box0751_10_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0751_11_valid,leaf_relativeHlawka330Band3Box0751_12_valid⟩,leaf_relativeHlawka330Band3Box0751_13_valid⟩,leaf_relativeHlawka330Band3Box0751_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0751 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(559/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0751.orders model_relativeHlawka330Band3Box0751.signs := by
    simpa only [model_relativeHlawka330Band3Box0751,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0751.orders model_relativeHlawka330Band3Box0751.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0751.orders model_relativeHlawka330Band3Box0751.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0751.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0750_5_valid
    · exact cap_relativeHlawka330Band3Box0750_0_valid
    · exact cap_relativeHlawka330Band3Box0750_1_valid
    · exact cap_relativeHlawka330Band3Box0750_2_valid
    · exact cap_relativeHlawka330Band3Box0751_4_valid
    · exact cap_relativeHlawka330Band3Box0751_5_valid
    · exact cap_relativeHlawka330Band3Box0751_6_valid
    · exact cap_relativeHlawka330Band3Box0751_7_valid
    · exact cap_relativeHlawka330Band3Box0751_8_valid
    · exact cap_relativeHlawka330Band3Box0750_6_valid
    · exact cap_relativeHlawka330Band3Box0750_7_valid
    · exact cap_relativeHlawka330Band3Box0750_4_valid
    · exact cap_relativeHlawka330Band3Box0750_3_valid
  have hExtra : model_relativeHlawka330Band3Box0751.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0751.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0751,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0751.signs i (model_relativeHlawka330Band3Box0751.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0751 p (279/80 : ℝ) (559/160:ℚ) (559/399:ℚ) supportGridRelative559d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative559d160n64,support_relativeHlawka330Band3Box0751,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0751 valid_relativeHlawka330Band3Box0751
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(559/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0750 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0751 p ha hb X h he ht

#print axioms solution
