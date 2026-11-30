-- Prove2me | solution 1 for Hlawka330.b0r44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:14:17.52596+00:00
-- url     : https://prove2.me/submissions/1eff5df0-f64e-44a8-88c8-625fdebc69ae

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

def gridExponentsRelative133d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111914586429, 10111914586432), (10224202940460, 10224202940463), (10336863420827, 10336863420830),
  (10449894405970, 10449894405973), (10563294293641, 10563294293644), (10677061500541, 10677061500544), (10791194461948, 10791194461951),
  (10905691631365, 10905691631368), (11020551480177, 11020551480180), (11135772497313, 11135772497316), (11251353188919, 11251353188922),
  (11367292078040, 11367292078043), (11483587704308, 11483587704311), (11600238623640, 11600238623643), (11717243407945, 11717243407948),
  (11834600644831, 11834600644834), (11952308937329, 11952308937332), (12070366903616, 12070366903619), (12188773176753, 12188773176756),
  (12307526404417, 12307526404420), (12426625248654, 12426625248657), (12546068385626, 12546068385629), (12665854505370, 12665854505373),
  (12785982311563, 12785982311566), (12906450521290, 12906450521293), (13027257864818, 13027257864821), (13148403085376, 13148403085379),
  (13269884938942, 13269884938945), (13391702194027, 13391702194030), (13513853631476, 13513853631479), (13636338044264, 13636338044267),
  (13759154237298, 13759154237301), (13882301027231, 13882301027234), (14005777242265, 14005777242268), (14129581721978, 14129581721981),
  (14253713317137, 14253713317140), (14378170889524, 14378170889527), (14502953311765, 14502953311768), (14628059467165, 14628059467168),
  (14753488249535, 14753488249538), (14879238563041, 14879238563044), (15005309322039, 15005309322042), (15131699450924, 15131699450927),
  (15258407883980, 15258407883983), (15385433565227, 15385433565230), (15512775448284, 15512775448287), (15640432496219, 15640432496222),
  (15768403681415, 15768403681418), (15896687985434, 15896687985437), (16025284398879, 16025284398882), (16154191921269, 16154191921272),
  (16283409560908, 16283409560911), (16412936334759, 16412936334762), (16542771268320, 16542771268323), (16672913395509, 16672913395512),
  (16803361758538, 16803361758541), (16934115407803, 16934115407806), (17065173401764, 17065173401767), (17196534806842, 17196534806845),
  (17328198697302, 17328198697305), (17460164155148, 17460164155151), (17592430270018, 17592430270021), (17724996139084, 17724996139087),
  (17857860866941, 17857860866944), (17991023565519, 17991023565522), (18124483353978, 18124483353981), (18258239358613, 18258239358616),
  (18392290712761, 18392290712764), (18526636556710, 18526636556713), (18661276037606, 18661276037609), (18796208309363, 18796208309366),
  (18931432532579, 18931432532582), (19066947874447, 19066947874450), (19202753508671, 19202753508674), (19338848615386, 19338848615389),
  (19475232381071, 19475232381074), (19611903998475, 19611903998478), (19748862666534, 19748862666537), (19886107590295, 19886107590298),
  (20023637980843, 20023637980846), (20161453055219, 20161453055222), (20299552036355, 20299552036358), (20437934152996, 20437934152999),
  (20576598639634, 20576598639637), (20715544736432, 20715544736435), (20854771689161, 20854771689164), (20994278749131, 20994278749134),
  (21134065173123, 21134065173126), (21274130223327, 21274130223330), (21414473167273, 21414473167276), (21555093277775, 21555093277778),
  (21695989832861, 21695989832864), (21837162115719, 21837162115722), (21978609414632, 21978609414635), (22120331022923, 22120331022926),
  (22262326238893, 22262326238896), (22404594365766, 22404594365769), (22547134711633, 22547134711636), (22689946589395, 22689946589398),
  (22833029316709, 22833029316712), (22976382215937, 22976382215940), (23120004614088, 23120004614091), (23263895842772, 23263895842775),
  (23408055238142, 23408055238145), (23552482140851, 23552482140854), (23697175895997, 23697175896000), (23842135853076, 23842135853079),
  (23987361365932, 23987361365935), (24132851792714, 24132851792717), (24278606495825, 24278606495828), (24424624841878, 24424624841881),
  (24570906201649, 24570906201652), (24717449950036, 24717449950039), (24864255466011, 24864255466014), (25011322132578, 25011322132581),
  (25158649336732, 25158649336735), (25306236469414, 25306236469417), (25454082925473, 25454082925476), (25602188103622, 25602188103625),
  (25750551406400, 25750551406403), (25899172240129, 25899172240132), (26048050014880, 26048050014883), (26197184144430, 26197184144433),
  (26346574046228, 26346574046231), (26496219141353, 26496219141356), (26646118854479, 26646118854482), (26796272613842, 26796272613845),
  (26946679851197, 26946679851200)
]

def supportGridRelative133d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative133d40n128[i.val]!⟩

theorem supportGridValidRelative133d40n128 : supportGridRelative133d40n128.Valid (133/93:ℚ) (133/93:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (531/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (232269889797/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (50041997203/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1232269889797/1000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1232269889797/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(531/160:ℚ)) ⟨1232269889797, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6962021404233/5000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6962021404233/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(531/160:ℚ)) ⟨6962021404233, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (531/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(234770611/194700000:ℚ),(287042047/129800000:ℚ),(22401/31250:ℚ),(232269889797/1000000000000:ℚ),(50041997203/312500000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0440_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(30321/12500000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_0_valid : cap_relativeHlawka330Band0Box0440_0.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_0) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30321/12500000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_1_valid : cap_relativeHlawka330Band0Box0440_1.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_1) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(86807/4000000:ℚ),(242397/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_2_valid : cap_relativeHlawka330Band0Box0440_2.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_2) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487961403007/2500000000000:ℚ),(1084329/50000000:ℚ),(1084329/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_3_valid : cap_relativeHlawka330Band0Box0440_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_3) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(150691/12500000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_4_valid : cap_relativeHlawka330Band0Box0440_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_4) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_5_valid : cap_relativeHlawka330Band0Box0440_5.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_5) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0440_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0440_6_valid : cap_relativeHlawka330Band0Box0440_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0440_6) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0440 : ChartReplay 128 136 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 18163869107931336657551883311340226260818331712011695723770014922883411511080145315950508143739684458913417121521078861199259261470088717738410354303858320135076151774112201787089729729907864615506502745874236514448221877290806655893499515438701365478592123552274312339065519710000649548051997574517265215315195428575533674292144911197176792629411785267120089859351193986519380034443525466924794833717998161787743756527574318075194986972087333548750032661948931602977738041383147496483403863293379134192178629820634406064632535551406898487763368002738530366877125385364664623725623992865619927899425404695436015737278991063380093054472904793010767390576061773480508229601495537407679516760715319585038642467419641000497059247720162923068060696759779191515878975675940664430940247168654278052798961096800302919244632567711630574296672259086461799120896413681803142566257059081055979766893683071152898093477651579321972315461926792230768555577853911080532464585840505858078001817892749809551983154392540427121639960408390215372625230197225178864267930044822636691041724952150228277719780197452146689215274366703343856456368814383037715588722341628498442531489211159728184277643434480583588494804520520174584779951812044859336789785783799107219286295109599767865110365024902003931225951471998976137468178777950247897425023341567171597504724549825529247261716264238594404252592521326803678069508390634500469722735363563737764304763514089789332070763746113548466097157828974632810608025483795953969626477968944529947782107002678396018404134282469400813703815384138782243658660400219168950932133871097860056804072792492107082182315720671411214218695947026472055023187863717782682950712020407413520906193313948690159154206475221296088239094781540024338967691792485771693511228605432492037507490929276540689813593442097174896627086496282335600188816851008119960061043387134703944405732232215251819959752004393922086607970719523373791861053126275883433631390821822026763209922610190633216111303835577749459744250568393771112531367436622712514588275202451663603132022540839416465800264984598038936344520036566829326507771043412970221608663712386119795194541442995711265160288822718321575269468614477320047602195777485297398420307120598464956533800423456573313205534327869869074985389183135710312913776057387855602160475985632354518156460155655713292448744236775012557553739189007564520647686912274566376082684206127389458421456502792163542580537666457757184728061094570370333380270895316610250619000396008467350141500349820524251526206323567685055139841171024182071290072027837251342343892020109541236191086607770478413021450500673920783179569090064789391098600187575434014127901635965558168207557579778026408489813658432977071887167406539265781413044196875365116552538303037280874855002789127879037841024053067691663496713757442534788299902663418329718524297141830298624638390924523770107538995486168750554974734507375703493895720814057919491112852751651991681985115686019185409723281060825350983223004568398178251986441235876291962346292803869547518404214192841893712969505374145344317675359055781903598242154397796000906820491863865693501912163763975987853903628173815696555826552879562217290208812279378371088520720938742555646738843792767233709691460925586625319110538932546749984143921913325723552378736602099215294128616779026346461274870904183566695037838316731397693093741477384092156523193382226155779629164177546213018984915777326994562690279705907472112618314687281157602948024178911011591738372723221806066037319661512 j.val
  caps := ![cap_relativeHlawka330Band0Box0440_0,cap_relativeHlawka330Band0Box0440_1,cap_relativeHlawka330Band0Box0440_2,cap_relativeHlawka330Band0Box0440_3,cap_relativeHlawka330Band0Box0440_4,cap_relativeHlawka330Band0Box0440_5,cap_relativeHlawka330Band0Box0440_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0440_0 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676724040560899859400714952733290699525095805089157728206761767249837705095244531046229428123621392183223235797161667237734236131550006422017069103572181448607072125080927292791384824505440162762748148507885446510380908144888312384416741941313665 (-687084963808357917030609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_1 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676531110940179869636215867000678935567764699502636664838572951273599710543138920935322254744815387579878177038197517188691510024679385398856003896800859503325590259185623635371732586444524729511100585111256158372061477574362072738962151611072641 (-171762225934928163541533/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_2 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676798300362259884114792092983546159413052293202407060585154827865305988601409327025700762991295644829579028773770803282498855800959002056088011441782869517612806580414737841986057332778195636521616937782153924460489821286425222390945926426861697 (-687098829626196624546741/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_3 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676653687799246972376961843698316942335638953532835733981967965695979696458149269994519024303231629632571559342696639448172674649445595183763008148615663840661701737887672806738669525303882107708585960299170079687429660323909588112962290584412289 (-171767952043407304764717/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_4 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675879442764023352825903197499050416531966762900567291012177402228061239185256033277349485534105343910091158040060792070873974086390207191035559805078303723457009938846892571079426714900280182798285752252636187129455694492763057504304013618012418 (-686927111401873697779629/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_5 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675407420273582862862448496517235708267894501732612840841979181407246439470582899726616262560270285988837515504867337343827403556906711099659640500234417776084558140762359676416685762431167455347813469412028410066859369408405803512987217289371906 (-686838914850669664080609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_6 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676391499387991888785005912651127606820143456141586385803550508247723093752950810088358435068585974713962906423424625380925781133296543948880954017746322674093976104427737075558960722601407888327012093780900260673636250842596422622381939882287362 (-687022839837136837942431/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_7 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675854307475242533995150073773213942163767071079148865391084211571072265842253544602840874829054568418520574638362389514500658292019245984011394519585299871272953460613303178978327429751457889597988864439372420472674016741408531623191533918183682 (-686922427584115662618411/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_8 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675274164172650544941753318786625729249748550561336160547096753687056779685928098840081728777122335203331565764021486240473793077266918731104634359046470199145207532088752243527766450866482185789955064329835619083605641725650373584505147405586562 (-686814021452438231720661/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_9 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675154895273869263637751732814498699837000449938858332321700843943838721082209103731132259207511918492874032681873268934658180807717748327804012962876150508932259859813201679592333179076260465666150720125466389154805659780526694855057331133440259 (-686791714570664840343411/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_10 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675641608233606640888434174228648912066594328300949149303639242262984743029685602597355923281818153078842811340690200222870211596167122998439584408891088099696262921415562149318567838890228947151621090741619518060057158131080914996100563041800322 (-85860334159665336858009/20281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_11 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675575240652454014226763455761414683277509588594247106262384574160386754993866876755339347514479768068618766395208466897458240158675496175823511246314238892791278343133881792984010084140329729809719401164514921213860313737357254694124844384346371 (-343435141133143086774063/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_12 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3676107874352211992005930972601385807720845096893504157821200788714492639981081755744057863287881672119106621733099410703729745671605279527785571948268469020717192168067844429231797593446139668884800793150224186397783065215715860714632197604728961 (-171742453476609605233467/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_13 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675950941590656605136305766274347501591017196565892491726947985355141677044069997342800822042711093998624437226300981206723743537075678933602924718974064028257803958078154233497479832843550374581539985846931701026263265095352866704906173028851970 (-686940481889146268981589/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_14 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675566332601922512117987260437852588569207394313045089220871236477821763226956178013426951463577160020377106852469137891417214844808866753347686066874839212972217858927341524559510430811309689820277786875712336190447651872859976199378646870614275 (-68686860103347287552007/16225000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0440_15 : ReplayLeaf 136 7 := (decodeReplayLeaf 16 3675284608992133360773874500888857152797802057462570405728907429853059470519360823087330767038192695482614480483713008468286629513040447240523017860733660900679567497966017340819462623569314393793513839644629310004146920500903503375421511311909126 (-171703994792532434870967/40562500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0440 : ChartTree 136 7 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0440_0)
            (.leaf leaf_relativeHlawka330Band0Box0440_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0440_2)
            (.leaf leaf_relativeHlawka330Band0Box0440_3)))
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0440_4)
              (.leaf leaf_relativeHlawka330Band0Box0440_5))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0440_6)
              (.leaf leaf_relativeHlawka330Band0Box0440_7)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0440_8)
              (.leaf leaf_relativeHlawka330Band0Box0440_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0440_10)
              (.leaf leaf_relativeHlawka330Band0Box0440_11)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0440_12)
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0440_13)
          (.leaf leaf_relativeHlawka330Band0Box0440_14))))
    (.leaf leaf_relativeHlawka330Band0Box0440_15)

private def supportIndex_relativeHlawka330Band0Box0440 {n : ℕ} (start : ℕ) (h : start+n≤136)
    (j : Fin n) : Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0440_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0440.support (supportIndex_relativeHlawka330Band0Box0440 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0440_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0440.support (supportIndex_relativeHlawka330Band0Box0440 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0440_through136 : ∀ j : Fin 8, ((model_relativeHlawka330Band0Box0440.support (supportIndex_relativeHlawka330Band0Box0440 128 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0440 : ∀ j, ((model_relativeHlawka330Band0Box0440.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0440 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0440_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0440 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0440_through128 a
    rwa [hEq] at hValid
  by_cases ht136 : j.val<136
  · let a : Fin 8 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0440 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0440_through136 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0440_0_valid : leaf_relativeHlawka330Band0Box0440_0.Valid model_relativeHlawka330Band0Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_1_valid : leaf_relativeHlawka330Band0Box0440_1.Valid model_relativeHlawka330Band0Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_2_valid : leaf_relativeHlawka330Band0Box0440_2.Valid model_relativeHlawka330Band0Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_3_valid : leaf_relativeHlawka330Band0Box0440_3.Valid model_relativeHlawka330Band0Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_4_valid : leaf_relativeHlawka330Band0Box0440_4.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_5_valid : leaf_relativeHlawka330Band0Box0440_5.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_6_valid : leaf_relativeHlawka330Band0Box0440_6.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_7_valid : leaf_relativeHlawka330Band0Box0440_7.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_8_valid : leaf_relativeHlawka330Band0Box0440_8.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_9_valid : leaf_relativeHlawka330Band0Box0440_9.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_10_valid : leaf_relativeHlawka330Band0Box0440_10.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0440_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_11_valid : leaf_relativeHlawka330Band0Box0440_11.Valid model_relativeHlawka330Band0Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0440_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_12_valid : leaf_relativeHlawka330Band0Box0440_12.Valid model_relativeHlawka330Band0Box0440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0440_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_13_valid : leaf_relativeHlawka330Band0Box0440_13.Valid model_relativeHlawka330Band0Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0440_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_14_valid : leaf_relativeHlawka330Band0Box0440_14.Valid model_relativeHlawka330Band0Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0440_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0440_15_valid : leaf_relativeHlawka330Band0Box0440_15.Valid model_relativeHlawka330Band0Box0440 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0440) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0440_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0440 : tree_relativeHlawka330Band0Box0440.Valid model_relativeHlawka330Band0Box0440 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0440_0_valid,leaf_relativeHlawka330Band0Box0440_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0440_2_valid,leaf_relativeHlawka330Band0Box0440_3_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0440_4_valid,leaf_relativeHlawka330Band0Box0440_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0440_6_valid,leaf_relativeHlawka330Band0Box0440_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0440_8_valid,leaf_relativeHlawka330Band0Box0440_9_valid⟩,⟨leaf_relativeHlawka330Band0Box0440_10_valid,leaf_relativeHlawka330Band0Box0440_11_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0440_12_valid,⟨leaf_relativeHlawka330Band0Box0440_13_valid,leaf_relativeHlawka330Band0Box0440_14_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0440_15_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0440 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0440.orders model_relativeHlawka330Band0Box0440.signs := by
    simpa only [model_relativeHlawka330Band0Box0440,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0440.orders model_relativeHlawka330Band0Box0440.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0440.orders model_relativeHlawka330Band0Box0440.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0440.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0440_0_valid
    · exact cap_relativeHlawka330Band0Box0440_1_valid
    · exact cap_relativeHlawka330Band0Box0440_2_valid
    · exact cap_relativeHlawka330Band0Box0440_3_valid
    · exact cap_relativeHlawka330Band0Box0440_4_valid
    · exact cap_relativeHlawka330Band0Box0440_5_valid
    · exact cap_relativeHlawka330Band0Box0440_6_valid
  have hExtra : model_relativeHlawka330Band0Box0440.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0440.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0440,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0440.signs i (model_relativeHlawka330Band0Box0440.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0440 p (531/160 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0440,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0440 valid_relativeHlawka330Band0Box0440
private def cap_relativeHlawka330Band0Box0441_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(86807/4000000:ℚ),(150691/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0441_3_valid : cap_relativeHlawka330Band0Box0441_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0441_3) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0441_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9985829161779/10000000000000:ℚ),(275247/20000000:ℚ),(242397/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0441_5_valid : cap_relativeHlawka330Band0Box0441_5.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0441_5) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(9665247517/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9665247517/2500000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0441_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2489014107287/2500000000000:ℚ),(1482057/50000000:ℚ),(48383/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0441_6_valid : cap_relativeHlawka330Band0Box0441_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0441_6) (p:=(531/160:ℚ)) (caps:=![⟨(9665247517/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9665247517/2500000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0441_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(242397/100000000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0441_7_valid : cap_relativeHlawka330Band0Box0441_7.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0441_7) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0441 : ChartReplay 128 115 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 4030093713427089976426061934179381106375491588932518807102917683400014200677190634945398711338309730708350905559767132083219700235583061119095202757906785946113731839270424161202417119999680209744442773611032155007487517819111116043454864787879111626389897403450340023856182092475600622149267191550337971083681953458182173029371187754852709792173563151082919333673767558713760138788863677891701199193280232478025353833077098431710393527770837679944117938189857487906575965304333039232619040978507931724472232190886130156074215401883382705816552147519547665905909691091261175349943521316704126859540506728808512888128148283139132685627940210467178649386605644307224417332174863667755881628682899030475217671435664891596873412116166059061322697627108832307475652074405277300010354727979736090638970590130004823071219503871134293560952327642689631922392013662616499679016780202111146642481831567795396725493556905135632433283922362772314055116588436476457210083194975027662137654801545102685957668291976142560437607638444025420882360865515218535697362130439305367932557177351022831292043559632116660148860948687553726334991070898207210707857336380610954975690979211867419430155387998983618545719644441184935922795115897277701694583563851886688051615752048985663824572737352487596587270407436098801013095191953565949512931937843637189330633324484108369886949094705575383248352288751130448132202610673805452424669429347606629659133368480060232160990015238015097035730586711999259462179412687180039850860838561732620343123910306041141011486795325212897295203945515460433575327740757982468039955628405441004642858717560778849906934741041201975972758860097236202678177605261650379410956629497559429116845632445102355878342250771098870276805503377452212556540144495278849231627215137730372370191491236341784478067925600297347087526707685102460512995162525851147243806482080315315800596896515932375824105855452806821306073920607573979226983321788208734165030322073074558434090519580655809893060873651018413287457238232033796222428543133768963853282163782349738280025271192719217942362193149933908466685928936803577372159333709049717543176061342694681013472207980064441050528534331674781915422353412680005454364438293486171072498873780698696754549695876134030922010918052200241197136903845322830602232049416293174415778075849568311565516027043292403533312450685125166327265289707730817255641479753136740837720850330164941394293767423779712188395143379053965029836297498584050349333588608789755011043344969568062749824387339218659053546675808608542526340382326034223647458464033258247238799694123142693556139307438944815357498772533161588999941562748201422615481331408258654190830183004296927728399331554273818332563669162342834747704711220827793596142960694090267040025603692993392456502268077909198705364259663366660361371321651787257065290088713106326311293518288539038077193405965160981412698433548704778149882681105064394437954416753252077051701805215818535363994012954746625845890484 j.val
  caps := ![cap_relativeHlawka330Band0Box0440_0,cap_relativeHlawka330Band0Box0440_1,cap_relativeHlawka330Band0Box0440_2,cap_relativeHlawka330Band0Box0441_3,cap_relativeHlawka330Band0Box0440_5,cap_relativeHlawka330Band0Box0441_5,cap_relativeHlawka330Band0Box0441_6,cap_relativeHlawka330Band0Box0441_7,cap_relativeHlawka330Band0Box0440_3,cap_relativeHlawka330Band0Box0440_6,cap_relativeHlawka330Band0Box0440_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0441_0 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3675691670435716168038850876079429565618438815058116686853518331196471261704292554146121182521285786107258786297986955679407975087730039968152285764488560792923855374197182517558387600008064007272541782793091274456090884242426996640820087583236352 (-85861503109105305929033/20281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_1 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3675351992403609499353729337510992912415376288118554944680552651103934702073803894160525936341941007094734049176114493780213737977135493992518959793121232455549680552936719751328498587659575227524011689156607965557030504300701369370134393964028160 (-27473142119670407940027/6490000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_2 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3666479886637486615244265261392624217926653760773293547570851120170477916741167054216314142620889896973307717051609104505119560526418776633162854622355953283656821763992207636890483934462637480953993140867946419194999919986868858829434476816375936 (-13703411792388556719/3245000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_3 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676544629297565249609092985692971321292901237291955623418473877476737128650099808377870571975844914871716032987261513744071534902563999536378988817304918686530722740313995398650141400660321363248275739891857466507518335158477093385144315643519233 (-687051428119505259280609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_4 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3674512317476763075633340774944619692303953938383031787261819632506549144893259082959913334057472129108259453604852159614826052732427779167624188545469599457665313498875529231490103854473396168328495671757508715695444153384699309184277452696150273 (-686671647930406661630609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_5 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3671278929556237931527700729912661327754499317297316623393392173778813081203428377546307189959349514820823151160150560070786163563532432525843971113508436304281620517374711966136749249135189782164554625449802994347009216786806309114303380042383490 (-34303369779602296616201/8112500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_6 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676817210434440897298648267247793037214519611459078002749805816975393364285781358838105550195490425437456353907223738210206700693111303593614557842495045321217118536115381741576443326892508273784381328310032879875298663835163166249998545332822273 (-27484094915915798517/6490000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_7 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3675402523450483970244768418138243600165669240497306825282959826177120444884344526171024249943120142558040760326441901205674653601268101684306335099497802731139442269815899904716289962448415656209128839600038054767288791640371420722351451484283137 (-686837989330988686685523/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_8 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3671776035241595639615322719304262042819312370148123168112996817799787907545747097739320645788791162222509579009263316234356587924515069072939293903891164596774206743319912912718749766698324812242355862295183218526186199329460039054938776533074050 (-686160304291201862781589/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_9 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676024159514761798189796568788303494896808847390860886550821719747698097914203161773267923524949756082943511363669347665999311136954191362327297571842884049587734767761606707585382113879403117567981790528318039961352109141373044465944863156035840 (-686954174982503189671741/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_10 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676280669694976671204646178409442834314761095646708489261030900111467490750453493350110861844586847565691143644118662178700551206879591772795754175752751972142971828855914849065042655301910220508530116045750413721643798004056210102340208126419200 (-171750523375585704066263/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_11 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676109489261956987819052215867606834112288567219446826200345532020700563424159906704231963768432719876988001088908601265011373664204602161601130078294873809788598656202332138105590776596075646127970329950763199640819704709747576268170300818071680 (-686970121748660281859543/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_12 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3674743848649786057139756943774410756147946404541586966015528135328027658709920631357269108694540608683357943962775701894203151112570329474849279119167339638328733383301096498719818671737442576228002957844330156993095333966259066187836345923170432 (-171678730326382328014987/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_13 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3675662159262464283814079535245217810914404196306703352046963567557852294925624829326691285387998890441955696678167391708488982683995755450464866688473393472130072019031650050255876054687366716851742289493477287519703243869436949717281841449623817 (-343443260282366543984991/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_14 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3675522261194030251054745646103980593711863808482815980855913501606825259596847133951799655228512535027603057133310102699977056223608080138351103560126742431820951777682371215077838522700012356280448654350306538917616439530340195340623521060839684 (-686860367512672994484543/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_15 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676004051283737338990214186097646144667182601419684890819182106584417856836383159885639356426261830318898682346603076466459382579847615512475399547849866447312286476121444373638743866683917555659552836387729043847111443186169553393567825970684164 (-686950406662225396333463/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_16 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676552860127880736873539820424287071703107712784418264944736739562914784984519389968253127965748424919037194149240178805745232227211461954310198681915022104080647797688815810406762727439504831845300686079610697624938756183659803717607908113211652 (-68705296586819571819507/16225000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0441_17 : ReplayLeaf 115 11 := (decodeReplayLeaf 16 3676739278015756502298253533083597038786120920570234350613982456384672359377867830028334310560192454093278141536541727763923594058446853155158712394904938126568403827073804852297498386496186808125859443399825638356961336630971414569613667035111554 (-343543899276265213582527/81125000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0441 : ChartTree 115 11 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0441_0)
          (.leaf leaf_relativeHlawka330Band0Box0441_1))
        (.leaf leaf_relativeHlawka330Band0Box0441_2))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0441_3)
                (.leaf leaf_relativeHlawka330Band0Box0441_4))
              (.leaf leaf_relativeHlawka330Band0Box0441_5))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0441_6)
                (.leaf leaf_relativeHlawka330Band0Box0441_7))
              (.leaf leaf_relativeHlawka330Band0Box0441_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0441_9)
            (.leaf leaf_relativeHlawka330Band0Box0441_10)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0441_11)
          (.leaf leaf_relativeHlawka330Band0Box0441_12))))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0441_13)
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0441_14)
            (.leaf leaf_relativeHlawka330Band0Box0441_15))
          (.leaf leaf_relativeHlawka330Band0Box0441_16))
        (.leaf leaf_relativeHlawka330Band0Box0441_17)))

private def supportIndex_relativeHlawka330Band0Box0441 {n : ℕ} (start : ℕ) (h : start+n≤115)
    (j : Fin n) : Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0441_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0441.support (supportIndex_relativeHlawka330Band0Box0441 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0441_through115 : ∀ j : Fin 51, ((model_relativeHlawka330Band0Box0441.support (supportIndex_relativeHlawka330Band0Box0441 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0441 : ∀ j, ((model_relativeHlawka330Band0Box0441.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0441 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0441_through64 a
    rwa [hEq] at hValid
  by_cases ht115 : j.val<115
  · let a : Fin 51 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0441 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0441_through115 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0441_0_valid : leaf_relativeHlawka330Band0Box0441_0.Valid model_relativeHlawka330Band0Box0441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0441_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_1_valid : leaf_relativeHlawka330Band0Box0441_1.Valid model_relativeHlawka330Band0Box0441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0441_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_2_valid : leaf_relativeHlawka330Band0Box0441_2.Valid model_relativeHlawka330Band0Box0441 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0441_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_3_valid : leaf_relativeHlawka330Band0Box0441_3.Valid model_relativeHlawka330Band0Box0441 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0441_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_4_valid : leaf_relativeHlawka330Band0Box0441_4.Valid model_relativeHlawka330Band0Box0441 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0441_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_5_valid : leaf_relativeHlawka330Band0Box0441_5.Valid model_relativeHlawka330Band0Box0441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0441_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_6_valid : leaf_relativeHlawka330Band0Box0441_6.Valid model_relativeHlawka330Band0Box0441 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0441_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_7_valid : leaf_relativeHlawka330Band0Box0441_7.Valid model_relativeHlawka330Band0Box0441 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0441_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_8_valid : leaf_relativeHlawka330Band0Box0441_8.Valid model_relativeHlawka330Band0Box0441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0441_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_9_valid : leaf_relativeHlawka330Band0Box0441_9.Valid model_relativeHlawka330Band0Box0441 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0441_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_10_valid : leaf_relativeHlawka330Band0Box0441_10.Valid model_relativeHlawka330Band0Box0441 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0441_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_11_valid : leaf_relativeHlawka330Band0Box0441_11.Valid model_relativeHlawka330Band0Box0441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0441_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_12_valid : leaf_relativeHlawka330Band0Box0441_12.Valid model_relativeHlawka330Band0Box0441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0441_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_13_valid : leaf_relativeHlawka330Band0Box0441_13.Valid model_relativeHlawka330Band0Box0441 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0441_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_14_valid : leaf_relativeHlawka330Band0Box0441_14.Valid model_relativeHlawka330Band0Box0441 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0441_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_15_valid : leaf_relativeHlawka330Band0Box0441_15.Valid model_relativeHlawka330Band0Box0441 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0441_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_16_valid : leaf_relativeHlawka330Band0Box0441_16.Valid model_relativeHlawka330Band0Box0441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0441_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0441_17_valid : leaf_relativeHlawka330Band0Box0441_17.Valid model_relativeHlawka330Band0Box0441 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0441_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0441 : tree_relativeHlawka330Band0Box0441.Valid model_relativeHlawka330Band0Box0441 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0441_0_valid,leaf_relativeHlawka330Band0Box0441_1_valid⟩,leaf_relativeHlawka330Band0Box0441_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0441_3_valid,leaf_relativeHlawka330Band0Box0441_4_valid⟩,leaf_relativeHlawka330Band0Box0441_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0441_6_valid,leaf_relativeHlawka330Band0Box0441_7_valid⟩,leaf_relativeHlawka330Band0Box0441_8_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0441_9_valid,leaf_relativeHlawka330Band0Box0441_10_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0441_11_valid,leaf_relativeHlawka330Band0Box0441_12_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0441_13_valid,⟨⟨⟨leaf_relativeHlawka330Band0Box0441_14_valid,leaf_relativeHlawka330Band0Box0441_15_valid⟩,leaf_relativeHlawka330Band0Box0441_16_valid⟩,leaf_relativeHlawka330Band0Box0441_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0441 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0441.orders model_relativeHlawka330Band0Box0441.signs := by
    simpa only [model_relativeHlawka330Band0Box0441,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0441.orders model_relativeHlawka330Band0Box0441.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0441.orders model_relativeHlawka330Band0Box0441.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0441.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0440_0_valid
    · exact cap_relativeHlawka330Band0Box0440_1_valid
    · exact cap_relativeHlawka330Band0Box0440_2_valid
    · exact cap_relativeHlawka330Band0Box0441_3_valid
    · exact cap_relativeHlawka330Band0Box0440_5_valid
    · exact cap_relativeHlawka330Band0Box0441_5_valid
    · exact cap_relativeHlawka330Band0Box0441_6_valid
    · exact cap_relativeHlawka330Band0Box0441_7_valid
    · exact cap_relativeHlawka330Band0Box0440_3_valid
    · exact cap_relativeHlawka330Band0Box0440_6_valid
    · exact cap_relativeHlawka330Band0Box0440_4_valid
  have hExtra : model_relativeHlawka330Band0Box0441.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0441.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0441,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0441.signs i (model_relativeHlawka330Band0Box0441.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0441 p (531/160 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0441,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0441 valid_relativeHlawka330Band0Box0441
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (531/160 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0440 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0441 p ha hb X h he ht

#print axioms solution
