-- Prove2me | solution 1 for Hlawka330.b3r27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:12:19.930665+00:00
-- url     : https://prove2.me/submissions/b1f79ac6-bd52-4d5f-adcb-2754d7d82837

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

def gridExponentsRelative139d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109863511595, 10109863511598), (10220071668478, 10220071668481), (10330622888198, 10330622888201),
  (10441515607618, 10441515607621), (10552748282526, 10552748282529), (10664319387272, 10664319387275), (10776227414403, 10776227414406),
  (10888470874314, 10888470874317), (11001048294908, 11001048294911), (11113958221262, 11113958221265), (11227199215305, 11227199215308),
  (11340769855502, 11340769855505), (11454668736545, 11454668736548), (11568894469059, 11568894469062), (11683445679304, 11683445679307),
  (11798321008895, 11798321008898), (11913519114524, 11913519114527), (12029038667690, 12029038667693), (12144878354431, 12144878354434),
  (12261036875076, 12261036875079), (12377512943984, 12377512943987), (12494305289305, 12494305289308), (12611412652740, 12611412652743),
  (12728833789309, 12728833789312), (12846567467118, 12846567467121), (12964612467143, 12964612467146), (13082967583010, 13082967583013),
  (13201631620781, 13201631620784), (13320603398752, 13320603398755), (13439881747243, 13439881747246), (13559465508409, 13559465508412),
  (13679353536037, 13679353536040), (13799544695366, 13799544695369), (13920037862895, 13920037862898), (14040831926207, 14040831926210),
  (14161925783791, 14161925783794), (14283318344867, 14283318344870), (14405008529221, 14405008529224), (14526995267034, 14526995267037),
  (14649277498726, 14649277498729), (14771854174795, 14771854174798), (14894724255660, 14894724255663), (15017886711515, 15017886711518),
  (15141340522173, 15141340522176), (15265084676927, 15265084676930), (15389118174404, 15389118174407), (15513440022426, 15513440022429),
  (15638049237876, 15638049237879), (15762944846560, 15762944846563), (15888125883080, 15888125883083), (16013591390702, 16013591390705),
  (16139340421235, 16139340421238), (16265372034901, 16265372034904), (16391685300220, 16391685300223), (16518279293889, 16518279293892),
  (16645153100666, 16645153100669), (16772305813257, 16772305813260), (16899736532204, 16899736532207), (17027444365772, 17027444365775),
  (17155428429850, 17155428429853), (17283687847837, 17283687847840), (17412221750543, 17412221750546), (17541029276087, 17541029276090),
  (17670109569798, 17670109569801), (17799461784116, 17799461784119), (17929085078498, 17929085078501), (18058978619322, 18058978619325),
  (18189141579796, 18189141579799), (18319573139869, 18319573139872), (18450272486139, 18450272486142), (18581238811767, 18581238811770),
  (18712471316391, 18712471316394), (18843969206045, 18843969206048), (18975731693069, 18975731693072), (19107757996038, 19107757996041),
  (19240047339671, 19240047339674), (19372598954762, 19372598954765), (19505412078100, 19505412078103), (19638485952389, 19638485952392),
  (19771819826181, 19771819826184), (19905412953797, 19905412953800), (20039264595261, 20039264595264), (20173374016222, 20173374016225),
  (20307740487892, 20307740487895), (20442363286973, 20442363286976), (20577241695592, 20577241695595), (20712375001236, 20712375001239),
  (20847762496685, 20847762496688), (20983403479949, 20983403479952), (21119297254207, 21119297254210), (21255443127744, 21255443127747),
  (21391840413889, 21391840413892), (21528488430958, 21528488430961), (21665386502196, 21665386502199), (21802533955714, 21802533955717),
  (21939930124439, 21939930124442), (22077574346055, 22077574346058), (22215465962947, 22215465962950), (22353604322147, 22353604322150),
  (22491988775286, 22491988775289), (22630618678533, 22630618678536), (22769493392551, 22769493392554), (22908612282441, 22908612282444),
  (23047974717697, 23047974717700), (23187580072153, 23187580072156), (23327427723934, 23327427723937), (23467517055413, 23467517055416),
  (23607847453160, 23607847453163), (23748418307895, 23748418307898), (23889229014447, 23889229014450), (24030278971707, 24030278971710),
  (24171567582581, 24171567582584), (24313094253950, 24313094253953), (24454858396627, 24454858396630), (24596859425312, 24596859425315),
  (24739096758555, 24739096758558), (24881569818709, 24881569818712), (25024278031897, 25024278031900), (25167220827964, 25167220827967),
  (25310397640446, 25310397640449), (25453807906523, 25453807906526), (25597451066990, 25597451066993), (25741326566212, 25741326566215),
  (25885433852089, 25885433852092), (26029772376024, 26029772376027), (26174341592879, 26174341592882), (26319140960948, 26319140960951),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative139d40n128[i.val]!⟩

theorem supportGridValidRelative139d40n128 : supportGridRelative139d40n128.Valid (139/99:ℚ) (139/99:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0270_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0270_0_valid : cap_relativeHlawka330Band3Box0270_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0270_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0270_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0270_1_valid : cap_relativeHlawka330Band3Box0270_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0270_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0270_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0270_2_valid : cap_relativeHlawka330Band3Box0270_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0270_2) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0270_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0270_3_valid : cap_relativeHlawka330Band3Box0270_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0270_3) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0270_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0270_4_valid : cap_relativeHlawka330Band3Box0270_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0270_4) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0270 : ChartReplay 128 90 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 54469779057894184152975274603077606810938560547378144209093832140690048759327600251373281272118245335352353390255187947641297959915521428105886624334424627707707778141369835965013188589358997595225066489560479971957695553056896543714265565375423827463539376200519615266413353075564970215929010277429754033205507771633480737583821398330947092992812605423753610135376379401262439326298216674647327103567072669589603059740398215320758183512111795397987351564023411703670842132203489560607624155317977124357658264349058348109051181141398447629100282030380892123521425603169146030464582161302560197938924499912608988295704330525996819711532118541022562191892753330811115191301184453636172589626695803975824359935113024544509597812872547696514798327322172569094448515613226284100285687204020577168049123556790099124766047149614306108216707652997747857965162669667988589434390987650790767147767646148274579331450857849620589375568756646843262914833698916523921491771395629081374228562765415518390603978640335881412725229709544609402511934943547373888901786372936022381476307574319368555180190030746074726267675047322899723010804230208046596755254323588297202361242968208442373372686201941356304932026862868960634187423956531244946285341331099843075705118201527482635308322516509915319238296149629752949218912282988102347248941852203177267350173221411939781527713930105470165240438006177403093029949559981389775786590274274769985675116955109690191787248814991831154354914678945552768541036034442434738167222664602579573769608059027345383841644151889849229311465934611157099691617116542494019898381505470789068417291707036757288688010059354070372282702071880775913699912155335496278621204172121833846716054000198963234785694148625631269688016206671233154886881446550449834469114538751968340946418900752568601474931549097236364540325044636544881994650071451509281998723570779111444672210838264025887033442581239250838817888649077392148444045314124848085458034501654540736588070167098159024474680547350929281700254261853671602874052186954793507059305055997365845783894931463797769401933649776703558512960965127345520755983263880442908645902305186809622748155845609214158696734179673689462019188057018034723938486771489699172096894705166105922693004731032486483851383460548228993136843882778630331024345716492220607395267799011302053935442955 j.val
  caps := ![cap_relativeHlawka330Band3Box0270_0,cap_relativeHlawka330Band3Box0270_1,cap_relativeHlawka330Band3Box0270_2,cap_relativeHlawka330Band3Box0270_3,cap_relativeHlawka330Band3Box0270_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0270_0 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953782280283157122080266474353032537091607768028133827332513828998194565128154332689910948441098786376065265698721651872811253114109399942185388276674076057861799662526107443754948814630036977108572859571083838785224328650579888239003998806982912 (-1813280835890644250911239/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_1 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953967526059119752139165718605607029441507051255989059316864338187636748067421177904070135291077267093080898864506183217147839202154718692485228397904190029187390747037035190828326486108547116751473059310133305573478311936280999925066215411269888 (-3626731614868391371568007/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_2 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953505609778054940162855647676724118795000864243890242589646664891071772373524537861632302849904312062724170985333008681612928800490693228487385600572091759331350098053829390503709171533136474751020309010177279455731589540090819274643390619840641 (-3626307904984563778760001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_3 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3952947710554860096259585969183904792719348080580009047168596007074165963204103243845950539784812601689452902931483445872564602934639113796445459498375184552423240845229765625958630417353730178501780644547433227057923283028068757760073030868209793 (-725159245648982868545223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_4 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3952885614670453824113464635122934339777953047528621434725187132437733172083487793077385554054484969896247676916626370418041238533909392829125833097695329288764759172464137611800067965324393080235426340372148203834607509319696743925292618089468033 (-725147845998301975835223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_5 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3952727457703124192521881433281926827025645932025807462215624147274994926116993913395062142317305797950052404102181793688317554498044246481678594857070584049057815437190486959397128453260764729627272188000636659280095356317540351595075814297165953 (-3625594211362660240217229/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_6 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3952251528172976932779043544398167861722172765074616463540703849790595486119326667257678287552136084077329192171672621850508776946145477054018639694294509803001840981667111966561796443123228352863142835978522657255716276046047363989481712838799491 (-725031523541611201314159/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_7 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3952542029598641152463141422694946464254942177983249249375086577520234282694867600945463041865186459100401025653513302342879689551282444385215843674602166587686307380470279948304983603756768342384290320694012696197405912112624556868934417334780164 (-3625424073893678440574409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_8 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953478416781695557360271507242839313668138528461285124037706090132227004043164247706028073582151374623924722160797565528335451551560407000589761850486173908306570251198013134548500346985234147614707892469115508706645805644634472185439079765754114 (-3626283114814919797049409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_9 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953318332341443865965166909598052436040307649076614657178050315518337290252084517804192324397904298930945776457278416678516135327127919019582377855544867863748350355268000791925425747017178122276145259984154700985408620304469601919046525905387778 (-3626136110067930806511909/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0270_10 : ReplayLeaf 90 5 := (decodeReplayLeaf 16 3953134388912049222172551197427196919778074488945890923469034748815759640875924067865496649232071919917166699402293568993913254263003987370363747253381306922417907969399866417346917066044610689636648550977269059365604088676459369542765324001722626 (-3625967427242168221003023/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0270 : ChartTree 90 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band3Box0270_0)
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band3Box0270_1)
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0270_2)
            (.leaf leaf_relativeHlawka330Band3Box0270_3))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0270_4)
            (.leaf leaf_relativeHlawka330Band3Box0270_5)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0270_6)
              (.leaf leaf_relativeHlawka330Band3Box0270_7))
            (.leaf leaf_relativeHlawka330Band3Box0270_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0270_9)
            (.leaf leaf_relativeHlawka330Band3Box0270_10)))))

private def supportIndex_relativeHlawka330Band3Box0270 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0270_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0270.support (supportIndex_relativeHlawka330Band3Box0270 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0270_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band3Box0270.support (supportIndex_relativeHlawka330Band3Box0270 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0270 : ∀ j, ((model_relativeHlawka330Band3Box0270.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0270 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0270_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0270 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0270_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0270_0_valid : leaf_relativeHlawka330Band3Box0270_0.Valid model_relativeHlawka330Band3Box0270 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band3Box0270_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_1_valid : leaf_relativeHlawka330Band3Box0270_1.Valid model_relativeHlawka330Band3Box0270 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0270_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_2_valid : leaf_relativeHlawka330Band3Box0270_2.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0270_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_3_valid : leaf_relativeHlawka330Band3Box0270_3.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0270_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_4_valid : leaf_relativeHlawka330Band3Box0270_4.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0270_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_5_valid : leaf_relativeHlawka330Band3Box0270_5.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0270_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_6_valid : leaf_relativeHlawka330Band3Box0270_6.Valid model_relativeHlawka330Band3Box0270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0270_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_7_valid : leaf_relativeHlawka330Band3Box0270_7.Valid model_relativeHlawka330Band3Box0270 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0270_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_8_valid : leaf_relativeHlawka330Band3Box0270_8.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0270_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_9_valid : leaf_relativeHlawka330Band3Box0270_9.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0270_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0270_10_valid : leaf_relativeHlawka330Band3Box0270_10.Valid model_relativeHlawka330Band3Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0270_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0270 : tree_relativeHlawka330Band3Box0270.Valid model_relativeHlawka330Band3Box0270 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0270_0_valid,⟨leaf_relativeHlawka330Band3Box0270_1_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0270_2_valid,leaf_relativeHlawka330Band3Box0270_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0270_4_valid,leaf_relativeHlawka330Band3Box0270_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0270_6_valid,leaf_relativeHlawka330Band3Box0270_7_valid⟩,leaf_relativeHlawka330Band3Box0270_8_valid⟩,⟨leaf_relativeHlawka330Band3Box0270_9_valid,leaf_relativeHlawka330Band3Box0270_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0270 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0270.orders model_relativeHlawka330Band3Box0270.signs := by
    simpa only [model_relativeHlawka330Band3Box0270,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0270.orders model_relativeHlawka330Band3Box0270.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0270.orders model_relativeHlawka330Band3Box0270.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0270.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0270_0_valid
    · exact cap_relativeHlawka330Band3Box0270_1_valid
    · exact cap_relativeHlawka330Band3Box0270_2_valid
    · exact cap_relativeHlawka330Band3Box0270_3_valid
    · exact cap_relativeHlawka330Band3Box0270_4_valid
  have hExtra : model_relativeHlawka330Band3Box0270.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0270.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0270,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0270.signs i (model_relativeHlawka330Band3Box0270.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0270 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0270,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0270 valid_relativeHlawka330Band3Box0270
private def cap_relativeHlawka330Band3Box0271_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0271_3_valid : cap_relativeHlawka330Band3Box0271_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0271_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0271_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0271_4_valid : cap_relativeHlawka330Band3Box0271_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0271_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0271_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0271_7_valid : cap_relativeHlawka330Band3Box0271_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0271_7) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0271 : ChartReplay 128 68 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 75797433125938763273998641091919518045656588090328828712526827928866543287607794955743799893809564372076790985161443762712122635197128630123167770762360806217069671185311224187824665036476761845147964384865358718550515439555848449352397356551541672211791703240236163453319956484630691755158743996616797855731715932998828415489727329566372016681627753096247979207508696402387500559961670553693753842784961843027472550063005993616289338196160229614499890511110285996551098762201531802885733447210938326015725977700741857144845320473718229555748351610219418466119874787902374505327759725393366394615658445007875544060510421186177360561589658908514662579537456231883239903412352844911838808641414456934121744351881482864350293151234044858535587292631936455035769740080369682456851748081329272272452732323943289713868424009261746331939500208662119169308784093915312666710086377809470707695685330147712162917257173509268670569346968206203626707619977282478644560016568854451076833277177899604679054020421275086160036550185443505069500326576665460611149418286576038544936534825377178817752959861511492327481605647722951289163398533619039770750663521159242398919641473231424629958942802919507015918548008455727874153118928808532808377420384520507624004713856513994421526894539853027819007898953135662980364555813693097006783758688726525687158574103018039623181571318324948060972396187070552340148865770574091997328062596768785093838800874002759888380608095573468907809190540456287478797205586364558902468288208199798617480524136936257502220945538371871950012399678242073222465342904616733661673993697181103632510889186635367652360333350630022642375351450779739053573251073090941155727997764919987842362043289053256040758508546587803708006116641118717018410874941879452 j.val
  caps := ![cap_relativeHlawka330Band3Box0270_1,cap_relativeHlawka330Band3Box0270_0,cap_relativeHlawka330Band3Box0270_3,cap_relativeHlawka330Band3Box0271_3,cap_relativeHlawka330Band3Box0271_4,cap_relativeHlawka330Band3Box0270_4,cap_relativeHlawka330Band3Box0270_2,cap_relativeHlawka330Band3Box0271_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0271_0 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3952318989725247139014226794521588115502147772487836881793768012946363339916518578974471540794546331007346570323391893064107572204666636678160779801099800581642689712113576962409481862237777763629846570489725604958038547180225945943425289786867841 (-725043910085854654538097/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_1 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3953727243117154058355209780409009785325748375473279641060986070621580915662613889228848179936843532921963382388334362435341671855691234273883691144341744130020076387556907070206140442423037427238041444307493203072370950089584911008217273679331586 (-906627808220024838208059/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_2 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3953394024724029715600599788585729341119813722496031043495682040839782393779053524644379490164568233429061558893794462216197617890373727949125071403105362378898067929751781200896267624701413169758217698593497535907084350788997739199384665801212162 (-3626205652113896704047501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_3 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3949126417346192138829374961396872942724373604459125191506671628518361243142336939246108000348221321370676362345133576315894960156001184369654001933435473866285873698897353167824636418835762554292173207031959227101586080122146154948477164894920833 (-362229114245687481238053/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_4 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3951848998895454657996290362711566573544321541351195867966391834631036235305836703817924543926761757751910065636119623891036778471479671822950598067195796271574137374815268895390098694929470425981405696631568382380889005624124181902702949277089922 (-3624788475979435353277821/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_5 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3952756760500924661724546847892399471681155493951255987052500790863489288826486490116711702797445762396021814459044256757925887401383390325078759787506323026187621125433593610497658846301503371839842682178676117339365179590657620472011888530595970 (-725124209155704051807723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_6 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3952231289707296197244348859444952589776601706573182427852588864407128597055038931699106701657136169130066891113126991781631787286902967820911876347839176245111034423796243153215273361314745557128391696398430156947644096451545553420610081032618246 (-3625139054798004419360001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_7 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3953500634814161317737977400268290433635142254178434277358306835535889069087092167340406125189243860851631119179044095182990153994412830423265056719264324972237633777915685384633579417857905404734602564938258436862935459632105063161410249898443010 (-3626303477975522040672501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_8 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3952716257522631169242824640506029547935992160889299903773721566061429248897519176098904775047115708785614695803719761877194803797410456958612059205030289859852963274158349341829234332877259512161590234511115261655963523085847424125858761012002946 (-725116783995111622370223/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0271_9 : ReplayLeaf 68 8 := (decodeReplayLeaf 16 3950552434745299224254041858054449659359861301234591488235489784836661776899264225125450199244414903743575917525384239095795771135517565880436812650862420418032211742792871286558392835520148716658024783577833473404993183062523999773375137074233606 (-724719832307428253866659/159275000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0271 : ChartTree 68 8 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0271_0)
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0271_1)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0271_2)
              (.leaf leaf_relativeHlawka330Band3Box0271_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0271_4)
            (.leaf leaf_relativeHlawka330Band3Box0271_5)))
        (.leaf leaf_relativeHlawka330Band3Box0271_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0271_7)
          (.leaf leaf_relativeHlawka330Band3Box0271_8))
        (.leaf leaf_relativeHlawka330Band3Box0271_9)))

private def supportIndex_relativeHlawka330Band3Box0271 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0271_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0271.support (supportIndex_relativeHlawka330Band3Box0271 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0271_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band3Box0271.support (supportIndex_relativeHlawka330Band3Box0271 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0271 : ∀ j, ((model_relativeHlawka330Band3Box0271.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0271 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0271_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0271 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0271_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0271_0_valid : leaf_relativeHlawka330Band3Box0271_0.Valid model_relativeHlawka330Band3Box0271 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0271_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_1_valid : leaf_relativeHlawka330Band3Box0271_1.Valid model_relativeHlawka330Band3Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0271_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_2_valid : leaf_relativeHlawka330Band3Box0271_2.Valid model_relativeHlawka330Band3Box0271 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0271_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_3_valid : leaf_relativeHlawka330Band3Box0271_3.Valid model_relativeHlawka330Band3Box0271 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0271_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_4_valid : leaf_relativeHlawka330Band3Box0271_4.Valid model_relativeHlawka330Band3Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0271_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_5_valid : leaf_relativeHlawka330Band3Box0271_5.Valid model_relativeHlawka330Band3Box0271 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0271_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_6_valid : leaf_relativeHlawka330Band3Box0271_6.Valid model_relativeHlawka330Band3Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0271_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_7_valid : leaf_relativeHlawka330Band3Box0271_7.Valid model_relativeHlawka330Band3Box0271 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0271_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_8_valid : leaf_relativeHlawka330Band3Box0271_8.Valid model_relativeHlawka330Band3Box0271 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0271_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0271_9_valid : leaf_relativeHlawka330Band3Box0271_9.Valid model_relativeHlawka330Band3Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0271_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0271 : tree_relativeHlawka330Band3Box0271.Valid model_relativeHlawka330Band3Box0271 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0271_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0271_1_valid,⟨leaf_relativeHlawka330Band3Box0271_2_valid,leaf_relativeHlawka330Band3Box0271_3_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0271_4_valid,leaf_relativeHlawka330Band3Box0271_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0271_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0271_7_valid,leaf_relativeHlawka330Band3Box0271_8_valid⟩,leaf_relativeHlawka330Band3Box0271_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0271 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0271.orders model_relativeHlawka330Band3Box0271.signs := by
    simpa only [model_relativeHlawka330Band3Box0271,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0271.orders model_relativeHlawka330Band3Box0271.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0271.orders model_relativeHlawka330Band3Box0271.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0271.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0270_1_valid
    · exact cap_relativeHlawka330Band3Box0270_0_valid
    · exact cap_relativeHlawka330Band3Box0270_3_valid
    · exact cap_relativeHlawka330Band3Box0271_3_valid
    · exact cap_relativeHlawka330Band3Box0271_4_valid
    · exact cap_relativeHlawka330Band3Box0270_4_valid
    · exact cap_relativeHlawka330Band3Box0270_2_valid
    · exact cap_relativeHlawka330Band3Box0271_7_valid
  have hExtra : model_relativeHlawka330Band3Box0271.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0271.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0271,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0271.signs i (model_relativeHlawka330Band3Box0271.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0271 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0271,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0271 valid_relativeHlawka330Band3Box0271
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0270 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0271 p ha hb X h he ht

#print axioms solution
