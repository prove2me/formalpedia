-- Prove2me | solution 1 for Hlawka330.b2r4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:28:32.374003+00:00
-- url     : https://prove2.me/submissions/0c9593a6-ecf0-4f37-b360-5c0b86202beb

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

def gridExponentsRelative273d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221730398324, 10221730398327), (10444879343477, 10444879343480), (10669434210821, 10669434210824),
  (10895382675428, 10895382675431), (11122712700653, 11122712700656), (11351412527295, 11351412527298), (11581470663317, 11581470663320),
  (11812875874086, 11812875874089), (12045617173106, 12045617173109), (12279683813197, 12279683813200), (12515065278118, 12515065278121),
  (12751751274571, 12751751274574), (12989731724606, 12989731724609), (13228996758361, 13228996758364), (13469536707153, 13469536707156),
  (13711342096867, 13711342096870), (13954403641659, 13954403641662), (14198712237925, 14198712237928), (14444258958543, 14444258958546),
  (14691035047358, 14691035047361), (14939031913909, 14939031913912), (15188241128375, 15188241128378), (15438654416732, 15438654416735),
  (15690263656115, 15690263656118), (15943060870362, 15943060870365), (16197038225744, 16197038225747), (16452188026864, 16452188026867),
  (16708502712715, 16708502712718), (16965974852897, 16965974852900), (17224597143975, 17224597143978), (17484362405983, 17484362405986),
  (17745263579049, 17745263579052), (18007293720162, 18007293720165), (18270446000042, 18270446000045), (18534713700140, 18534713700143),
  (18800090209734, 18800090209737), (19066569023138, 19066569023141), (19334143737010, 19334143737013), (19602808047746, 19602808047749),
  (19872555748976, 19872555748979), (20143380729141, 20143380729144), (20415276969152, 20415276969155), (20688238540131, 20688238540134),
  (20962259601228, 20962259601231), (21237334397507, 21237334397510), (21513457257906, 21513457257909), (21790622593260, 21790622593263),
  (22068824894393, 22068824894396), (22348058730264, 22348058730267), (22628318746177, 22628318746180), (22909599662049, 22909599662052),
  (23191896270725, 23191896270728), (23475203436354, 23475203436357), (23759516092806, 23759516092809), (24044829242146, 24044829242149),
  (24331137953144, 24331137953147), (24618437359844, 24618437359847), (24906722660155, 24906722660158), (25195989114508, 25195989114511),
  (25486232044528, 25486232044531), (25777446831765, 25777446831768), (26069628916444, 26069628916447), (26362773796268, 26362773796271),
  (26656877025239, 26656877025242)
]

def supportGridRelative273d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative273d80n64[i.val]!⟩

theorem supportGridValidRelative273d80n64 : supportGridRelative273d80n64.Valid (273/193:ℚ) (273/193:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0040_0_valid : cap_relativeHlawka330Band2Box0040_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0040_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0040_1_valid : cap_relativeHlawka330Band2Box0040_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0040_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0040_2_valid : cap_relativeHlawka330Band2Box0040_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0040_2) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0040_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0040_3_valid : cap_relativeHlawka330Band2Box0040_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0040_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0040_4_valid : cap_relativeHlawka330Band2Box0040_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0040_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0040 : ChartReplay 64 86 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 718073395180513716231031217048562886443922281106195967321337817215907375119828843241035640761547213629272515623303607665660172791410522379249702372548310964517223444573659655996186675348054126908259549266305743922823841133697936520738589709123577224061458771659398109096002643462725735185131667443013524455360377201703002613846140908780805834517105090491831289693851097708605694934560873750618680525967569949290647216239336643854307629520091559485584201911644575956091376113307846027149193744235984533140431386386663475864468811304080761873236020723931026579937501473659817415192644845906757317856919880051860323677105656037843575180868719879888757009227419670351791009356092205945393449386058727566353148362231834992801041629780755154578871789446373705576991279201833328464691573273244555314914587319050180153061364414070445329348765979099786901821018403745973656615470611597812323762884620671377771280771988851805136011937281415805733010123431185102008540751863605024595398450673929791183015438114883264190599246756399176111267623615189250826707799596230548173794513840254595493836467421359864061931823024490207853271733464826464866419698600753323141039853908301232305769591870365363520962693294061506671257041901788118484349810086038637373669313553606424126923648207462047423319579387318182397795636796139542455633645067602043443803570034929747174062409623594070418672219549759050688867525700869392178621643761820960881875084521790450983991898241858089451276268121749246461021924367301861436310780927009552249243939280139138677138636782705033504647214046366374519238891972934626193297346156104541891701052693866271440554317147921310756883505053662787648419935838049531949998836662661357896541416058971947078276477376628706261612025033693620537281332231449315251885720484034141627866921739932494569180188788410449537319470105478208678664945751757118803460409720094858965329250712414919999530250489751660406396897741014571949871592162678160316476316943414369253769879057315402832674183755314568353945146253605506521833988817361125507515951008327512737170969343718169863333836809250763782842403256601817414646473644534060559759154330139481520555767421328927486328096998855256862347377667560112356191988423861237611228859766321 j.val
  caps := ![cap_relativeHlawka330Band2Box0040_0,cap_relativeHlawka330Band2Box0040_1,cap_relativeHlawka330Band2Box0040_2,cap_relativeHlawka330Band2Box0040_3,cap_relativeHlawka330Band2Box0040_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0040_0 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3833502135437457873892632548226970565941284787826482730091140831571248558431449106887476304686810864753338955273808749247420533655006370268429411925816937356479390901338488373592757716026095105045008069712212095140887353629007434644897202546606336 (-110382550132960449/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_1 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3831582190078621942605315903397641148900860579773068883677631121474192304937120371564203195125597454297612751226930156796949472606463124942732369327801627352583400078693250658934412504277404551640378086877117874218914250792687911529428106167767169 (-110327263866542259/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_2 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832454189247308739025774865721192563868788209852761620246815421594964174090130181925712660620182482172260787952846607095697651843227480058408724911666363589273113447316536246385783565890027125440886939186973066364670836496140732997353066492002562 (-220704753660356691/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_3 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832922304698042211932280127827939709455390688994509473483214859167785933132639822367766928350979450056266044652875094428487302485464288247726436033000243310476449236114826896020202737021201484062665008189561303019462360815795415574255354405863553 (-44146341038886153/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_4 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832157644933565450625613834728497055330022390545482520864192103268032424749051389370035856751120359026903927747304478822964632302523926059028026698802426415299638659795973407747233800712976691376882500582832780277881050763626036677416837576732801 (-55171917006913743/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_5 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832072497514889678012617564743004317047090359252788576380314205155228634506180429713962340472754886457272715134458049354960480410564251833094784948351054162533877616782694898183630823237497686682630968868380110841089489062938762206399433351172225 (-220682766580070223/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_6 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3831863601125233833152664797226473972593101339109779039975863483984047382102004693292101661224849223436540933256948316291310104237883142069577732926913011544897756480758122071286208510460870720101793633172479365899208960383888827861051314085281921 (-22067073385941873/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_7 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3833346531069402707141480106340630844805304608206994357340239427235584446227054033675433991861324140465817924574785659456086665800243442894320940941619763325990353262074252701953797331148832929596096965688922185020962833304070867216338741762654466 (-220756135270591899/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_8 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832616930474561024547528055909376916270978900224187188956392608748334504238974634148754909462282517805456307356656025678813891833738786477228089249967252323771066041779769869303370370719469569555968305895343711947055967346223881712192542960189698 (-220714120164885351/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_9 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832472187676891361001758064667217318754758418300270338173101183085191626841668233803664308584644322784100496289083743422453946614867780533104631938784393121375636011739553242265984355813730365689948259606869149351700333216169504511918722774401282 (-55176446804753511/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0040_10 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3832189526377572272064740470286876923153821922589363432431378112920507631934463288042178909682992128936389483457839646783271476090676439986629509569830903427311331129950272199306585812451314517522075554671108530574958256305868231078093116872786178 (-8827580149197033/2000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0040 : ChartTree 86 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band2Box0040_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0040_1)
        (.leaf leaf_relativeHlawka330Band2Box0040_2))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0040_3)
            (.leaf leaf_relativeHlawka330Band2Box0040_4))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0040_5)
            (.leaf leaf_relativeHlawka330Band2Box0040_6)))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0040_7)
            (.leaf leaf_relativeHlawka330Band2Box0040_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0040_9)
            (.leaf leaf_relativeHlawka330Band2Box0040_10)))))

private def supportIndex_relativeHlawka330Band2Box0040 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0040_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0040.support (supportIndex_relativeHlawka330Band2Box0040 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0040_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band2Box0040.support (supportIndex_relativeHlawka330Band2Box0040 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0040 : ∀ j, ((model_relativeHlawka330Band2Box0040.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0040_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0040_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0040_0_valid : leaf_relativeHlawka330Band2Box0040_0.Valid model_relativeHlawka330Band2Box0040 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band2Box0040_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_1_valid : leaf_relativeHlawka330Band2Box0040_1.Valid model_relativeHlawka330Band2Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0040_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_2_valid : leaf_relativeHlawka330Band2Box0040_2.Valid model_relativeHlawka330Band2Box0040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0040_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_3_valid : leaf_relativeHlawka330Band2Box0040_3.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0040_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_4_valid : leaf_relativeHlawka330Band2Box0040_4.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0040_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_5_valid : leaf_relativeHlawka330Band2Box0040_5.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0040_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_6_valid : leaf_relativeHlawka330Band2Box0040_6.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0040_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_7_valid : leaf_relativeHlawka330Band2Box0040_7.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0040_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_8_valid : leaf_relativeHlawka330Band2Box0040_8.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0040_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_9_valid : leaf_relativeHlawka330Band2Box0040_9.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0040_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0040_10_valid : leaf_relativeHlawka330Band2Box0040_10.Valid model_relativeHlawka330Band2Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0040_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0040 : tree_relativeHlawka330Band2Box0040.Valid model_relativeHlawka330Band2Box0040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0040_0_valid,⟨⟨leaf_relativeHlawka330Band2Box0040_1_valid,leaf_relativeHlawka330Band2Box0040_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0040_3_valid,leaf_relativeHlawka330Band2Box0040_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0040_5_valid,leaf_relativeHlawka330Band2Box0040_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0040_7_valid,leaf_relativeHlawka330Band2Box0040_8_valid⟩,⟨leaf_relativeHlawka330Band2Box0040_9_valid,leaf_relativeHlawka330Band2Box0040_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0040 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0040.orders model_relativeHlawka330Band2Box0040.signs := by
    simpa only [model_relativeHlawka330Band2Box0040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0040.orders model_relativeHlawka330Band2Box0040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0040.orders model_relativeHlawka330Band2Box0040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0040.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0040_0_valid
    · exact cap_relativeHlawka330Band2Box0040_1_valid
    · exact cap_relativeHlawka330Band2Box0040_2_valid
    · exact cap_relativeHlawka330Band2Box0040_3_valid
    · exact cap_relativeHlawka330Band2Box0040_4_valid
  have hExtra : model_relativeHlawka330Band2Box0040.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0040.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0040.signs i (model_relativeHlawka330Band2Box0040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0040 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0040 valid_relativeHlawka330Band2Box0040
private def cap_relativeHlawka330Band2Box0041_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0041_3_valid : cap_relativeHlawka330Band2Box0041_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0041_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0041_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0041_4_valid : cap_relativeHlawka330Band2Box0041_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0041_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0041_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0041_7_valid : cap_relativeHlawka330Band2Box0041_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0041_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0041_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0041_8_valid : cap_relativeHlawka330Band2Box0041_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0041_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0041 : ChartReplay 64 72 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 2679386182626624816581676367260307567199150163569130444043299441912443606539413836615230030270144948169148792489876005154811580996605654642222959680182999464640772215026765746621704162597733441164983202523645794516636509367501673981299605371945060779841666893506446194715116942334321735253190720884551037173757582852004786521010224328419003251319952771997118378032541245177957283209581872522757697658289830591616268347595197292986184014369764730103412907768882549381412247530123023104178486426214313951063088589898291132585215614850066458188604187510033140784573703026143928251279222352173125332240485874837183932435941054309590481420959348513301251143894527371637049219460132070274066827319001026322031983290125735302038798873918619598204233534796238221491135480496591472956829399073361279994020687792564082997615960690836730174025945080785264853573013862273331602765354932882406477466789748574309283861849417133419944723469600392364428002320982727222665363809880899443649836456171849301327999242420163990652832973065548632793143516798653019519224040783213725731491919913836819550652295343072299847150506295681109835537168773346782662914790199931834049199495345304374627651402432585889068807760454088369011233245002762849473558061397184350717250591080224468049950227931072659423220019565761105831303519354094794088076591372262437377037870250264961143354699606703603959861858199920446019553609944023760659873437852040780984918533746052416858502524219533791624050435260270750366739903683676582667983607851681960116616196439097780721024094599651041954799150130989752401319757115908907497058787119416793002948890818594407974594538680628362643641582209292684227160519690869654333205302285667416089952231052030835954367216982871456001715828585730634446703807895932475981478501745178756198338436188254829060334455210392374005389950823920067666035586204547735115836546327 j.val
  caps := ![cap_relativeHlawka330Band2Box0040_1,cap_relativeHlawka330Band2Box0040_0,cap_relativeHlawka330Band2Box0040_3,cap_relativeHlawka330Band2Box0041_3,cap_relativeHlawka330Band2Box0041_4,cap_relativeHlawka330Band2Box0040_4,cap_relativeHlawka330Band2Box0040_2,cap_relativeHlawka330Band2Box0041_7,cap_relativeHlawka330Band2Box0041_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0041_0 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3833489815238915645048590420344431460576321288898274361958652686617424984140331933884607314985254371792069618643603316609305062708234390648910807778150202846245088989913610624986148356692108942603425396986596049141106327924697156305663990148386945 (-27595548211432947/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_1 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3833520785040324376130237361906520012166390376495422049414199854153953870695516260993442154326677812856808765502730109599466614620624415674887558025798039847954433285074613234627067065119360235193914682141610949579776076407197241097314686631084290 (-220766170341561381/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_2 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3833446186628856434542629637924332627295627939571002610117915187052728458471921774848926290161869244236898980263873677448870497395835666353743772135773694609423087990274237667689182000487581872522637437588384034219525976051890980144467247740944642 (-220761871806462987/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_3 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3829285892608298613307098090658959067231901245145199660075452402792795666434880953323447799233017093435774696466626380085380135741262022566200116872865914935459604236206696819193395595216944239895286092122707423236873981935732069939245682779422978 (-44104458262552401/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_4 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3831843180331033303793945750969900404634401810767321315769753426582765092658866916069456403477876419848341697823396452340010763764624523176161408830025663006228546367879980144020649457218682234826920830125511219324486450948729914029514789554749570 (-2206695578773839/500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_5 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3832621019842787476470306683327251255627701873171645204013967695739217392906072714669047967695193868339227739864367695512554787812049884008648470452932520661434931982324333765953706566445840550353055666385630325828293350107165256747489210591662210 (-220714352584417209/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_6 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3833485022603541675083580232960441012703802904384908432460579953490127081183319395053459844292008548917746418410026241548634038282958078447348258207741653154569194420391111783578190408903500475126544635644381816863083473898072335455998769641226502 (-220764108506265111/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_7 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3833530031700963790659985358311408416036194680944574980954070486637581215625140345788687066509200951689141948217972346017543478385331735470125579179324669254115728453227054456494689028338471655148175011188328646052981979841793826074835221430599938 (-55191675810796323/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_8 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3832621254265170337125261514324707566911483644016826230650263803046403029660858063226487418492584019743360105704425505423404799768418584903317072172540402803275919702486514108743418521148157223156676911760570757323559765840361542082734354094264450 (-110357183753920809/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0041_9 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3832281315763750506753408310690489622743941948791983419399538795338434345096316605748095234911931111544251884059913463552513076176111942942169593620295393067023676491856172813599029861645757616404512851660930204889716674815170855414649511262748934 (-220694790395872137/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0041 : ChartTree 72 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0041_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0041_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0041_2)
              (.leaf leaf_relativeHlawka330Band2Box0041_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0041_4)
            (.leaf leaf_relativeHlawka330Band2Box0041_5)))
        (.leaf leaf_relativeHlawka330Band2Box0041_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0041_7)
          (.leaf leaf_relativeHlawka330Band2Box0041_8))
        (.leaf leaf_relativeHlawka330Band2Box0041_9)))

private def supportIndex_relativeHlawka330Band2Box0041 {n : ℕ} (start : ℕ) (h : start+n≤72)
    (j : Fin n) : Fin 72 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0041_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0041.support (supportIndex_relativeHlawka330Band2Box0041 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0041_through72 : ∀ j : Fin 8, ((model_relativeHlawka330Band2Box0041.support (supportIndex_relativeHlawka330Band2Box0041 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0041 : ∀ j, ((model_relativeHlawka330Band2Box0041.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0041_through64 a
    rwa [hEq] at hValid
  by_cases ht72 : j.val<72
  · let a : Fin 8 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0041_through72 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0041_0_valid : leaf_relativeHlawka330Band2Box0041_0.Valid model_relativeHlawka330Band2Box0041 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0041_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_1_valid : leaf_relativeHlawka330Band2Box0041_1.Valid model_relativeHlawka330Band2Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0041_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_2_valid : leaf_relativeHlawka330Band2Box0041_2.Valid model_relativeHlawka330Band2Box0041 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0041_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_3_valid : leaf_relativeHlawka330Band2Box0041_3.Valid model_relativeHlawka330Band2Box0041 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0041_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_4_valid : leaf_relativeHlawka330Band2Box0041_4.Valid model_relativeHlawka330Band2Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0041_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_5_valid : leaf_relativeHlawka330Band2Box0041_5.Valid model_relativeHlawka330Band2Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0041_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_6_valid : leaf_relativeHlawka330Band2Box0041_6.Valid model_relativeHlawka330Band2Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0041_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_7_valid : leaf_relativeHlawka330Band2Box0041_7.Valid model_relativeHlawka330Band2Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0041_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_8_valid : leaf_relativeHlawka330Band2Box0041_8.Valid model_relativeHlawka330Band2Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0041_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0041_9_valid : leaf_relativeHlawka330Band2Box0041_9.Valid model_relativeHlawka330Band2Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0041_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0041 : tree_relativeHlawka330Band2Box0041.Valid model_relativeHlawka330Band2Box0041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0041_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0041_1_valid,⟨leaf_relativeHlawka330Band2Box0041_2_valid,leaf_relativeHlawka330Band2Box0041_3_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0041_4_valid,leaf_relativeHlawka330Band2Box0041_5_valid⟩⟩,leaf_relativeHlawka330Band2Box0041_6_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0041_7_valid,leaf_relativeHlawka330Band2Box0041_8_valid⟩,leaf_relativeHlawka330Band2Box0041_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0041 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0041.orders model_relativeHlawka330Band2Box0041.signs := by
    simpa only [model_relativeHlawka330Band2Box0041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0041.orders model_relativeHlawka330Band2Box0041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0041.orders model_relativeHlawka330Band2Box0041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0041.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0040_1_valid
    · exact cap_relativeHlawka330Band2Box0040_0_valid
    · exact cap_relativeHlawka330Band2Box0040_3_valid
    · exact cap_relativeHlawka330Band2Box0041_3_valid
    · exact cap_relativeHlawka330Band2Box0041_4_valid
    · exact cap_relativeHlawka330Band2Box0040_4_valid
    · exact cap_relativeHlawka330Band2Box0040_2_valid
    · exact cap_relativeHlawka330Band2Box0041_7_valid
    · exact cap_relativeHlawka330Band2Box0041_8_valid
  have hExtra : model_relativeHlawka330Band2Box0041.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0041.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0041.signs i (model_relativeHlawka330Band2Box0041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0041 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0041 valid_relativeHlawka330Band2Box0041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0041 p ha hb X h he ht

#print axioms solution
