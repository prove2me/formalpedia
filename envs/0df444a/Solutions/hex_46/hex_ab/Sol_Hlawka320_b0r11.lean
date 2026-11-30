-- Prove2me | solution 1 for Hlawka320.b0r11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:01:46.354873+00:00
-- url     : https://prove2.me/submissions/5751bde0-adaf-4fb5-9e93-b0b7248965ec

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

def gridExponentsRelative257d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227670295896, 10227670295899), (10456929262366, 10456929262369), (10687763661790, 10687763661793),
  (10920160563473, 10920160563476), (11154107332103, 11154107332106), (11389591616807, 11389591616810), (11626601340758, 11626601340761),
  (11865124691313, 11865124691316), (12105150110631, 12105150110634), (12346666286746, 12346666286749), (12589662145081, 12589662145084),
  (12834126840351, 12834126840354), (13080049748858, 13080049748861), (13327420461130, 13327420461133), (13576228774905, 13576228774908),
  (13826464688428, 13826464688431), (14078118394044, 14078118394047), (14331180272075, 14331180272078), (14585640884965, 14585640884968),
  (14841490971669, 14841490971672), (15098721442285, 15098721442288), (15357323372911, 15357323372914), (15617288000712, 15617288000715),
  (15878606719191, 15878606719194), (16141271073649, 16141271073652), (16405272756826, 16405272756829), (16670603604723, 16670603604726),
  (16937255592570, 16937255592573), (17205220830968, 17205220830971), (17474491562169, 17474491562172), (17745060156495, 17745060156498),
  (18016919108899, 18016919108902), (18290061035648, 18290061035651), (18564478671125, 18564478671128), (18840164864756, 18840164864759),
  (19117112578037, 19117112578040), (19395314881677, 19395314881680), (19674764952832, 19674764952835), (19955456072440, 19955456072443),
  (20237381622652, 20237381622655), (20520535084343, 20520535084346), (20804910034711, 20804910034714), (21090500144957, 21090500144960),
  (21377299178043, 21377299178046), (21665300986521, 21665300986524), (21954499510436, 21954499510439), (22244888775291, 22244888775294),
  (22536462890085, 22536462890088), (22829216045408, 22829216045411), (23123142511599, 23123142511602), (23418236636958, 23418236636961),
  (23714492846013, 23714492846016), (24011905637850, 24011905637853), (24310469584477, 24310469584480), (24610179329252, 24610179329255),
  (24911029585349, 24911029585352), (25213015134277, 25213015134280), (25516130824434, 25516130824437), (25820371569707, 25820371569710),
  (26125732348118, 26125732348121), (26432208200497, 26432208200500), (26739794229205, 26739794229208), (27048485596884, 27048485596887),
  (27358277525247, 27358277525250)
]

def supportGridRelative257d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative257d80n64[i.val]!⟩

theorem supportGridValidRelative257d80n64 : supportGridRelative257d80n64.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box0110_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0110_0_valid : cap_relativeHlawka320Band0Box0110_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0110_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0110_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0110_1_valid : cap_relativeHlawka320Band0Box0110_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0110_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0110_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0110_2_valid : cap_relativeHlawka320Band0Box0110_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0110_2) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0110_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0110_3_valid : cap_relativeHlawka320Band0Box0110_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0110_3) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0110_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0110_4_valid : cap_relativeHlawka320Band0Box0110_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0110_4) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0110 : ChartReplay 64 72 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 5548344593541982849786908408218713462582035531759384134390100515913994794594172584475667139407776538838132658837880805582397118710981223578473325476757614730558225347353498119529437613048748457745295917325771987454945288442744111691839182255838544644453231081278482377006992376606181263512203296087265335291889705943116489121725981036273437542535390760010919283658989260582372568764121149353074861524058275795263410583088740686441272474204505001887704880796290597794856186891439545409302552856286529951189968840524410550375861559436951270529315940395994329520103128005119894613979471000709108459712030393418076457696914290417642270413945632499538441431680965045189122897121182572636535510404818938611325410081775286550872377897514289161973534322715451039145909557959601807824982624536047736102889061460115802439868685412176353849392490462993482533495389010338389164662137414785729564950878714428342448310647036251574293531849768543305243564640235232211118191522596648201619972515616490922457193409340045816438411442816981295189110725690821889558836269628977945330852751258818864229603401891325304988647670781259838537370176126095360317516753663501590746899419797283237084895896428607549895837656069218759848652231946770850567835992516150925953780752187966178083509383421504929977020282452632866563956189846629393493849979093100589335678584751444948428788279740080656019685101230535522498852450611862650789929927706209256868731664747798300627482706507238463462380553332825896839828028727600852913476847160193202275388158802893794840449939732027811541386721942878060648129007452740985504760316754077464834966735811633301048971737166015647996361726472139511838562946594805740704867838298448355943318017268500229693235435768066987293445524421066819690464424812339098405536565893142084566684919642941386754181024078233562170398642552308746121226346688500399542610829163 j.val
  caps := ![cap_relativeHlawka320Band0Box0110_0,cap_relativeHlawka320Band0Box0110_1,cap_relativeHlawka320Band0Box0110_2,cap_relativeHlawka320Band0Box0110_3,cap_relativeHlawka320Band0Box0110_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0110_0 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3442002639382743699495546791477855209196150419827262926688974542936180299519359218033600261704193550232368564033040047296843265121189670222823162125485136622103560095929171051440201029964299835377683354032143828413887237877633296656559044001726720 (-39643857100536561/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_1 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3452145783306271276428908973639453628931890655345107862335974108886932461271932953393285846911309150181947406334406148707256840855026796842921305810687950377899403181478679768905955230220739115298801109250801370786830708563867165281242129938415745 (-248504258899180353/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_2 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3453073783377422409705956684954783319371620001628774732320087877321651929226629489026077329852617493571580654141663852375894097051954973756875017895715559335106272762116412110764707960183305100636250518975609816298475404512524054745690285093355778 (-994284273821636979/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_3 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3453723419892932284309402248567378011347152372149533671118059335119036835334292234040318483384595415510711982155230345246893005411899001215433463157654560230725452750075756925173895002835327401562607894087321706233894584620299393123186324628242688 (-497235666254920281/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_4 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3452722306085401739103674558940264772826304536441240908047490766126096664149075690703777541040919515928053193661982135852120369407667898490365817724219857190410227312831277947914766562870031844338311386622074987306574524714494498299338071357763713 (-62136440745654843/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_5 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3451136047964455224874117390987019049450125303430796531509754013480884411763767683455365014561797561438091150858272059550643144743753341576223509912339356780019249232619532404022277914901307807147023164323856352187857746833601290824014903892443393 (-993726297882789357/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_6 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3453046069442435713440836387621620378496863255370475631668209529965688602775431220161195051243236998877959950321902229166753577619947820141010519368861359217294331016886864209076934369077457989983832319787561039071023901535910741628010617476153601 (-497138135618437851/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_7 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3452949435327022032208782651392721569697332505117458518107655746111546229999026253100513973638301729381763448967465678910784293103673517612553858443260404164398342602739637393483961112430946471085402651406674058681418385726057100705102500211654914 (-994248458418398859/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_8 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3451489791339505659156543846991442246879116454676358724596643200352206891580457030450003557560503977716824108655276675474740447842982602977973982479930145972509584546631881647045977883281962656880690459831572743331322852900032132584048413905715458 (-62114261076437211/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0110_9 : ReplayLeaf 72 5 := (decodeReplayLeaf 16 3453236837167851772684465978745000589012850774171072974638040900673859405155843035551315854137528948467248905198463162047167003628221881766417731238299676983180050748367114550972716870308673287510086124925026911550983985293064923589569134484717826 (-497165604877303467/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0110 : ChartTree 72 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band0Box0110_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0Box0110_1)
        (.leaf leaf_relativeHlawka320Band0Box0110_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band0Box0110_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0Box0110_4)
            (.leaf leaf_relativeHlawka320Band0Box0110_5))
          (.leaf leaf_relativeHlawka320Band0Box0110_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box0110_7)
            (.leaf leaf_relativeHlawka320Band0Box0110_8))
          (.leaf leaf_relativeHlawka320Band0Box0110_9))))

private def supportIndex_relativeHlawka320Band0Box0110 {n : ℕ} (start : ℕ) (h : start+n≤72)
    (j : Fin n) : Fin 72 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box0110_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box0110.support (supportIndex_relativeHlawka320Band0Box0110 0 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0110_through72 : ∀ j : Fin 8, ((model_relativeHlawka320Band0Box0110.support (supportIndex_relativeHlawka320Band0Box0110 64 (by decide) j)).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0110 : ∀ j, ((model_relativeHlawka320Band0Box0110.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0110 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0110_through64 a
    rwa [hEq] at hValid
  by_cases ht72 : j.val<72
  · let a : Fin 8 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0110 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0110_through72 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box0110_0_valid : leaf_relativeHlawka320Band0Box0110_0.Valid model_relativeHlawka320Band0Box0110 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0Box0110_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_1_valid : leaf_relativeHlawka320Band0Box0110_1.Valid model_relativeHlawka320Band0Box0110 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box0110_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_2_valid : leaf_relativeHlawka320Band0Box0110_2.Valid model_relativeHlawka320Band0Box0110 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0110_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_3_valid : leaf_relativeHlawka320Band0Box0110_3.Valid model_relativeHlawka320Band0Box0110 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0Box0110_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_4_valid : leaf_relativeHlawka320Band0Box0110_4.Valid model_relativeHlawka320Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0Box0110_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_5_valid : leaf_relativeHlawka320Band0Box0110_5.Valid model_relativeHlawka320Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0Box0110_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_6_valid : leaf_relativeHlawka320Band0Box0110_6.Valid model_relativeHlawka320Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0Box0110_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_7_valid : leaf_relativeHlawka320Band0Box0110_7.Valid model_relativeHlawka320Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box0110_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_8_valid : leaf_relativeHlawka320Band0Box0110_8.Valid model_relativeHlawka320Band0Box0110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box0110_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0110_9_valid : leaf_relativeHlawka320Band0Box0110_9.Valid model_relativeHlawka320Band0Box0110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0Box0110_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0110 : tree_relativeHlawka320Band0Box0110.Valid model_relativeHlawka320Band0Box0110 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band0Box0110_0_valid,⟨leaf_relativeHlawka320Band0Box0110_1_valid,leaf_relativeHlawka320Band0Box0110_2_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box0110_3_valid,⟨⟨⟨leaf_relativeHlawka320Band0Box0110_4_valid,leaf_relativeHlawka320Band0Box0110_5_valid⟩,leaf_relativeHlawka320Band0Box0110_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box0110_7_valid,leaf_relativeHlawka320Band0Box0110_8_valid⟩,leaf_relativeHlawka320Band0Box0110_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0110 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0110.orders model_relativeHlawka320Band0Box0110.signs := by
    simpa only [model_relativeHlawka320Band0Box0110,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0110.orders model_relativeHlawka320Band0Box0110.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0110.orders model_relativeHlawka320Band0Box0110.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0110.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0110_0_valid
    · exact cap_relativeHlawka320Band0Box0110_1_valid
    · exact cap_relativeHlawka320Band0Box0110_2_valid
    · exact cap_relativeHlawka320Band0Box0110_3_valid
    · exact cap_relativeHlawka320Band0Box0110_4_valid
  have hExtra : model_relativeHlawka320Band0Box0110.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0110.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0110,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0110.signs i (model_relativeHlawka320Band0Box0110.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0110 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0Box0110,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0110 valid_relativeHlawka320Band0Box0110
private def cap_relativeHlawka320Band0Box0111_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0111_1_valid : cap_relativeHlawka320Band0Box0111_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0111_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0111_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0111_3_valid : cap_relativeHlawka320Band0Box0111_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0111_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0111_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0111_4_valid : cap_relativeHlawka320Band0Box0111_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0111_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0111_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0111_7_valid : cap_relativeHlawka320Band0Box0111_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0111_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0111 : ChartReplay 64 62 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n64 (by decide) (257/177:ℚ) 701868709759765158788730717655431369662410304691626342688462978121124547591645474744774043602226956336173427084140922743480187934467763541444327633083802171851311836900899094902917357667230277558382645835187445444363716945943860714195068449245921131408490935005240793445943144528679929695575907982673201830396230969329463713228069644673040411403015818685939828573969752930556792801274823058317121795733614322107924551105240564428613647920552131424684788936067576487845710494243019229410769583919392309285716348369476038338498537825676708682767805286513384052821084692619120973264838401596240011012198543439010911876648059098805264000716579907578366601556736728033181670658470594170260932060934888513575703502356414180630610803204348799748862645865429457320704115512801958452560574198046665145345712284834785210791858628820020947064839652504815093592336631209477729051102204993943742722510184075140028644092592817173189349638873770086366058762672241371663926591959244414453233883354384333519957937325156919903165940541387364337549610485046574432286891029497159882886720104623704296238294258659775793273026379071649768164608577741565581449202719419527818463799212819304803234099800436010180004012983650712053840258530187040164182681500676579245902345615020110485861533290005365172971210162427482791107010505426811888894730718499747993301152756730976630815261934354005887914811388743449973292335360567212439690123760854839706932785464395350572063947655533478578156601341205742640791432812007737940796422247334576883758371932127884765659169913375522761206890530272086430467045298516333929780327212269991892947 j.val
  caps := ![cap_relativeHlawka320Band0Box0110_1,cap_relativeHlawka320Band0Box0111_1,cap_relativeHlawka320Band0Box0110_3,cap_relativeHlawka320Band0Box0111_3,cap_relativeHlawka320Band0Box0111_4,cap_relativeHlawka320Band0Box0110_2,cap_relativeHlawka320Band0Box0110_4,cap_relativeHlawka320Band0Box0111_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0111_0 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3452061651717919503144714766709403886745915241483474515690219806995108304777919573394310557715818815254044015133659383432623373857519955668955341548317560743577296882635266097852713940700028206314518294707040973714642541866537515640255773154148608 (-496996410718472297/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_1 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3452061104732360555969047390904226176475210903776055482850653330526531009660703683512144847209134071823987349628837904178254449202827224253323152260700756146646406555666582885813157880652776753269258081768051637773884411991419414442717227875238144 (-3882783883533637/976562500000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_2 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3450795328055093689118911657023310687204801119062586366958637844063868219380921493161925630742802996418198868242423051892090973289212503292297687128832642527031319507723283537537523249016609593634823376143329270326389275374127986251139094745383168 (-993628187796514569/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_3 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3444516324542350740562089735430523643952574668464555275975219911821347938944462756354375147537673721322811634485125975096945663321723403627731350522349286880014944932749312152156826873300223830658069571536822749707454007892923846757565087195279488 (-991820219132630997/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_4 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3453221782041515020056958532955196126022890962628519818595352883845581639096309719992037699571985495784860009515865637753633261050783628482844399929922937757439814813070175327406444263598575172724724002293026674586475008030365532966284421342363904 (-62145429197707641/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_5 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3440677137091826422231875996364878447177717601177094936316286723817318236176839174327414347010807570382131879948493411259983602281850437263257049639025221253498352318247847149854690465341178956308852874388302918992862497498509728043965466311536768 (-123839345504797309/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_6 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3453745611878466793044326079634080957568682566957402308072890674564330954968483598379195193742038738216497590550747234128689425085271518512479513115849830533356874522161132118324462303401527589880190854213741434522125861155309867604557720896340224 (-248619428826718743/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_7 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3452608793558454658174910699919679716758076766785655789660181559786146191712724376898803911051237609178250782951354914788618153857904476015490496242207177911048039261449267549222131160145660225601661024328790233922048947080179462690186313578774784 (-994150384537460703/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_8 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3450381103705382578901260052450981823723137653306736947165424400810215182937845731497158437473858645194880545665884069426891908466743545726541832991621996288113193606749219150801003796673312298252976902213536670426800706041611130616475686867239168 (-993508940392529153/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_9 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3449576383760445266633730270497811418366821174909265456548056901538705632712508070266571569532574295551198295943171505105948365309448322341785540087626546257274037399152562969826098062609244044434986803729596645314530581662007574614210875363152000 (-39731088482192163/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_10 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3451540374480242284269750320795869872287716741082719630816549315845735486489706876719665220922554715184767004925229303638506983905085239634175417977934643386488736125445774970968711972004715796908823017921497949581673779658933196133222654312907008 (-993842726514449741/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_11 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3452679146320107715676815495483260573594922138980524453707587257056462161417045724288898990245616485323862503738333737208507824305296063161792509673858252220771159587980796208211231859291429390717753262040559848548530951953733536445591360667058432 (-124271327952987483/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0111_12 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3449407521504319048925772936564365179951839769346191792632318545965560427645518846519747171969726700265007735475749482800171401808726106062592591598737525869550249110102588384394289026022622320991142373427393499777778243393903825226114090153660544 (-993228581938757357/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0111 : ChartTree 62 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0111_0)
            (.leaf leaf_relativeHlawka320Band0Box0111_1))
          (.leaf leaf_relativeHlawka320Band0Box0111_2))
        (.leaf leaf_relativeHlawka320Band0Box0111_3))
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0Box0111_4)
        (.leaf leaf_relativeHlawka320Band0Box0111_5)))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0Box0111_6)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0Box0111_7)
            (.leaf leaf_relativeHlawka320Band0Box0111_8)))
        (.leaf leaf_relativeHlawka320Band0Box0111_9))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0Box0111_10)
          (.leaf leaf_relativeHlawka320Band0Box0111_11))
        (.leaf leaf_relativeHlawka320Band0Box0111_12)))

private theorem support_relativeHlawka320Band0Box0111 : ∀ j, ((model_relativeHlawka320Band0Box0111.support j).witness).Valid supportGridRelative257d80n64 (257/177:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0Box0111_0_valid : leaf_relativeHlawka320Band0Box0111_0.Valid model_relativeHlawka320Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0Box0111_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_1_valid : leaf_relativeHlawka320Band0Box0111_1.Valid model_relativeHlawka320Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0Box0111_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_2_valid : leaf_relativeHlawka320Band0Box0111_2.Valid model_relativeHlawka320Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0Box0111_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_3_valid : leaf_relativeHlawka320Band0Box0111_3.Valid model_relativeHlawka320Band0Box0111 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0111_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_4_valid : leaf_relativeHlawka320Band0Box0111_4.Valid model_relativeHlawka320Band0Box0111 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box0111_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_5_valid : leaf_relativeHlawka320Band0Box0111_5.Valid model_relativeHlawka320Band0Box0111 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0111_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_6_valid : leaf_relativeHlawka320Band0Box0111_6.Valid model_relativeHlawka320Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box0111_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_7_valid : leaf_relativeHlawka320Band0Box0111_7.Valid model_relativeHlawka320Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0Box0111_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_8_valid : leaf_relativeHlawka320Band0Box0111_8.Valid model_relativeHlawka320Band0Box0111 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0Box0111_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_9_valid : leaf_relativeHlawka320Band0Box0111_9.Valid model_relativeHlawka320Band0Box0111 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0111_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_10_valid : leaf_relativeHlawka320Band0Box0111_10.Valid model_relativeHlawka320Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box0111_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_11_valid : leaf_relativeHlawka320Band0Box0111_11.Valid model_relativeHlawka320Band0Box0111 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box0111_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0111_12_valid : leaf_relativeHlawka320Band0Box0111_12.Valid model_relativeHlawka320Band0Box0111 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0111) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0111_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0111 : tree_relativeHlawka320Band0Box0111.Valid model_relativeHlawka320Band0Box0111 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box0111_0_valid,leaf_relativeHlawka320Band0Box0111_1_valid⟩,leaf_relativeHlawka320Band0Box0111_2_valid⟩,leaf_relativeHlawka320Band0Box0111_3_valid⟩,⟨leaf_relativeHlawka320Band0Box0111_4_valid,leaf_relativeHlawka320Band0Box0111_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box0111_6_valid,⟨leaf_relativeHlawka320Band0Box0111_7_valid,leaf_relativeHlawka320Band0Box0111_8_valid⟩⟩,leaf_relativeHlawka320Band0Box0111_9_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box0111_10_valid,leaf_relativeHlawka320Band0Box0111_11_valid⟩,leaf_relativeHlawka320Band0Box0111_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0111 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0111.orders model_relativeHlawka320Band0Box0111.signs := by
    simpa only [model_relativeHlawka320Band0Box0111,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0111.orders model_relativeHlawka320Band0Box0111.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0111.orders model_relativeHlawka320Band0Box0111.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0111.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0110_1_valid
    · exact cap_relativeHlawka320Band0Box0111_1_valid
    · exact cap_relativeHlawka320Band0Box0110_3_valid
    · exact cap_relativeHlawka320Band0Box0111_3_valid
    · exact cap_relativeHlawka320Band0Box0111_4_valid
    · exact cap_relativeHlawka320Band0Box0110_2_valid
    · exact cap_relativeHlawka320Band0Box0110_4_valid
    · exact cap_relativeHlawka320Band0Box0111_7_valid
  have hExtra : model_relativeHlawka320Band0Box0111.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0111.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0111,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0111.signs i (model_relativeHlawka320Band0Box0111.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0111 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n64,support_relativeHlawka320Band0Box0111,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0111 valid_relativeHlawka320Band0Box0111
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(257/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box0110 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0Box0111 p ha hb X h he ht

#print axioms solution
