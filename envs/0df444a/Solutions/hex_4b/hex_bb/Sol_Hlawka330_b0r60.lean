-- Prove2me | solution 1 for Hlawka330.b0r60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:33:26.15635+00:00
-- url     : https://prove2.me/submissions/bc87f7fc-32fc-45ad-84e6-716212486d81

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

def gridExponentsRelative267d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223838349296, 10223838349299), (10449154829856, 10449154829859), (10675936584281, 10675936584284),
  (10904171057878, 10904171057881), (11133845987178, 11133845987181), (11364949389037, 11364949389040), (11597469550306, 11597469550309),
  (11831395018019, 11831395018022), (12066714590068, 12066714590071), (12303417306333, 12303417306336), (12541492440254, 12541492440257),
  (12780929490788, 12780929490791), (13021718174758, 13021718174761), (13263848419553, 13263848419556), (13507310356167, 13507310356170),
  (13752094312547, 13752094312550), (13998190807244, 13998190807247), (14245590543344, 14245590543347), (14494284402666, 14494284402669),
  (14744263440204, 14744263440207), (14995518878811, 14995518878814), (15248042104108, 15248042104111), (15501824659604, 15501824659607),
  (15756858242010, 15756858242013), (16013134696757, 16013134696760), (16270646013682, 16270646013685), (16529384322894, 16529384322897),
  (16789341890797, 16789341890800), (17050511116271, 17050511116274), (17312884526999, 17312884527002), (17576454775935, 17576454775938),
  (17841214637903, 17841214637906), (18107157006327, 18107157006330), (18374274890073, 18374274890076), (18642561410418, 18642561410421),
  (18912009798121, 18912009798124), (19182613390598, 19182613390601), (19454365629205, 19454365629208), (19727260056606, 19727260056609),
  (20001290314240, 20001290314243), (20276450139874, 20276450139877), (20552733365236, 20552733365239), (20830133913731, 20830133913734),
  (21108645798234, 21108645798237), (21388263118950, 21388263118953), (21668980061358, 21668980061361), (21950790894202, 21950790894205),
  (22233689967567, 22233689967570), (22517671711002, 22517671711005), (22802730631709, 22802730631712), (23088861312786, 23088861312789),
  (23376058411532, 23376058411535), (23664316657790, 23664316657793), (23953630852354, 23953630852357), (24243995865422, 24243995865425),
  (24535406635087, 24535406635090), (24827858165882, 24827858165885), (25121345527368, 25121345527371), (25415863852753, 25415863852756),
  (25711408337566, 25711408337569), (26007974238360, 26007974238363), (26305556871450, 26305556871453), (26604151611697, 26604151611700),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative267d80n64[i.val]!⟩

theorem supportGridValidRelative267d80n64 : supportGridRelative267d80n64.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0600_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_0_valid : cap_relativeHlawka330Band0Box0600_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_1_valid : cap_relativeHlawka330Band0Box0600_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_2_valid : cap_relativeHlawka330Band0Box0600_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_2) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_3_valid : cap_relativeHlawka330Band0Box0600_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_4_valid : cap_relativeHlawka330Band0Box0600_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_4) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_5_valid : cap_relativeHlawka330Band0Box0600_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_6_valid : cap_relativeHlawka330Band0Box0600_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0600_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0600_7_valid : cap_relativeHlawka330Band0Box0600_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0600_7) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0600 : ChartReplay 64 144 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 55255659825851377116577489027296524612830601519835644205401394430178423986840747019608252110408970323614879424790853827292083093710529395252327496136169255529538534769011528425091182561034848192354934968113618796494881164435237775695820194710795113443396546733251742724097109818968723705380499678210142574246741537386734212311439408556975484986147216154583646559888500240728359986520018372162301816900526982967467507144983001542860571501790088858238487013682284664265126116305958209098592721399864615601674705017573329471278810561630225263426997331158383306899253635192985294099545419846331700701328098021570389046956118765078515721471364330394806326393651128645922773218188886979758173783846165370002295500487340159479972994577292473896004738343582782246574330424205408245673736480454854010784938674906141557901936826093931864871239985559421111681050212488670703609248434865401670734163093979859670438255586073103188784935869164303464737915498281247061140430140194115283403447017215112920102376025518396940187599490279187232512315193071984820575622090660916990922595367339222541486210523339875770726261637286736948524253580797214431864893516909337148882245894506803675735201350613599641267586401680637556796381131792337904445026407524916859131973337200989059973837564405863837109957594088334717455941607564462537781411248846521220259112778632696117011479183085766002015251336349805029277319492813863644505143500908010908193776888435008472768403502538009941220018679948189748433862955936005913420340194152022322992728629539318539704950805028250559068853570418712754544044967945769111614145114244080826912642966123169628253030591653496224811998599613491878829123362186947728977813062058288747962565481869050749735645654474997668415555819209711188215025664707360147613721874555556014733763248686894072552242223549659996232855024614469391264046494492976437871862149235184936524772927152405715917449731831968719302144204107785362838189501721254272756229678443243989727820313818655713996481370605642914483808560189372293900423040715116918284396456696928344990801978865353400126785846121699645627237728119669034943682808608166166274244446219465194139492946456551838212553718750991539790036793931094193156474254901523670703310065352427251424014614517273435466712677108136174889350760046125431183204575673549924808341128043791572373380028294034923945394992748623908800690513604630441736091909427026714457600696832081012430824323852893144179603264211188801950871656000184097306170371620863007683310704727819385446701666305435885094656284771030513440950546036957797537265806143938474330421682590976287557495532391886755177582598502700406913780561282442583968710018122230030305240306919742786126416703084804725865864827079673532177244965796184070967427658234385810243476372320171125191197124338583524957750498387042461855152718500411643362632375037265022823149094156930411554504838289974502287463935599741810292338060803598259502246512736212729007934693368706615006631450697147692029506619698935545106710008790704374763259742490236698632050454019143514251989782363438741964888400006297000033898559903974111442283429782666934442402695222391958992482856843547229734702579503330367488054632498640619280596889700281133566381571179606367419817685361044975744733728866317839757008335636888008589827238891504844269690078174533985234032136686282596092502711166838775734331182874821238524290369504764221227440526827364974866148722262799237240387656214556029208608554361815897730215931337872340941222768941398469715159037003430286917946706680098610351029637361052757358648246121044497107103285481915326074542694713191703477548986965412682191633190003953228210897058438375411585202914622153054399668805345899818169807434645879031430505350909053468119 j.val
  caps := ![cap_relativeHlawka330Band0Box0600_0,cap_relativeHlawka330Band0Box0600_1,cap_relativeHlawka330Band0Box0600_2,cap_relativeHlawka330Band0Box0600_3,cap_relativeHlawka330Band0Box0600_4,cap_relativeHlawka330Band0Box0600_5,cap_relativeHlawka330Band0Box0600_6,cap_relativeHlawka330Band0Box0600_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0600_0 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687280992083237247287159578900086705959984342416372701604262622064534123255038981083357747709491785734634518611467690348961675722919372683302531097509814791140042460500853491682616422689031224443014327035334966813416127151074361340947892300959873 (-621319904211928796212257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_1 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687047819953537959180487443884118674214223033956630337416294754557002077645769614285976207440642682415843001178489153631686103119528703929532229261659122008537196840701755748382717693054612676774960064848323136565399547597287605035992661444837505 (-621280612710037727092257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_2 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686812980820230094533776339630594409305277590990123581160046308724401536975673198160236312975013948037264174888357219371276645445709957674927252540250771521760454190029629272723738272741042834440672218944893343079739048784573523160275470737866881 (-621241046785232832397743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_3 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686768753130749509317568462603945091462452808753860295943159140247034459444323530702432206060952839612489176503151998128663764261585090450574584757147438176239796398979307577410809586719761675611277739453663969659551695811112839343115259657830529 (-155308394414914161505083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_4 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686685767607377488346668190189914231284182036385825312634812599260563947684303231283138605668653767214514305123099787106795306632831040635169917890162453898371622033573155119285854801294194426991478566381745609890421937764627237199659668894711937 (-310609802120322472962423/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_5 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686414540910933906002089942574082201527522168651931861396949799946317610040964689308360865751568947200381210939429859148472535972978280453620417240674867332141862790122019729395916295233876284055776342575935764467377137832968610734931592578691201 (-621173889984168399187767/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_6 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686773415531466366385038247909380941777067401776455697549061564360913914211366289493647651438170311196626232856587160265414343427155215381983346969425724718851966410220007128876123416008283660569634772480411881900939624378984342419909179845849217 (-155308589801134352590083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_7 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686564779611124601969937400756867607478510072360725325022886827801723473840856902369004479768444371686662420152241393067207773458122274843846055904697375588791665731117567537144568841766974294251816325531562263840580857185756233571408037688209537 (-155299803185957672095083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_8 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688260799500900141690510291601896270273588400847331645012894499709639072314841622411506634841685186527461546400533636309949009127393091494148184617758228820875645897693832237019776232158672414767255595279487799002689340746827929530506139371774081 (-621485002269928724727411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_9 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3672097063670835046995122244178632675955869597387427830620920030962234340995916158352256291638084295033796703677573727284336759174456696652237877115754528926868132524101160361276811181635556812984155920874249915186018196698865827599754067527098497 (-61876135968299499447/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_10 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687868298291958646949068285282187212395537334308556598913823477477168639838239878581509036026883186670356776351351967429755201985827517521134404601944571828867477036921660332252417676320815927094239254083066618004000908750271228263665082635063554 (-24856754290452459168723/5852000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_11 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686435456596830464341860875269389145372666494900651156815814459467916246121315740881627179629088261568401732585404331711194577171683487355244309415104897396057226039082811555331188104242914507045681668074298394208308135245170734027275400276807938 (-155294354071099092844917/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_12 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687229054502068856076675714694826698892545675358463492937484476833627777083953381289879595928899281934907981544104178892165564697782064157132460464405614439044504119688368725392992038290603425909350138778707675933984306850572087864465668476965122 (-621311141426193721172589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_13 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3685685799864827778079185570210348598624353033217150678706405139037156327133436547732863461334403816825453198623800241546736618238386883742318001233750635277150143824339486932967638335376170426563481181173811891638294417916805628747954793693253890 (-310525544336788900787589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_14 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687507496198504215207935363937370243321294881140485383765739762085434726683159404110809362468287917011355899463391647206006948051150007868708212747313202922472664258771141876963319835381574971178676250245787893600206527123746583847814131576934530 (-155339514321644534573691/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_15 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686078457355357499834592903499887780863092152534060837359597120939363575439184913327986022293055921496003080487509581794804545043258949257428321249885382555927602378611218631192113246862357740730648616025567694805293706519873255907944962612363394 (-155279315196905665111191/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_16 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687276772480354317966421040333135514325938286652249697029261675960663577265904931098467989179123429769283662895231099543523778130891490712419777225642837530809274095198550928063311594689529158351323393119430094620249585685830552989119098140168455 (-621319182351851518122507/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_17 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3685742425893644407407502441490473564858030174984157665866659853480318430677034437140010526594938010386202852104697061205488329585891466669777865303892462242899333053872722748163427080749758145410890701237362272999066530722824795779886839946744071 (-155265160777650533378691/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_18 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688318675782423038324773054012199238890370975708400328998468063549164239699085757960669965102413370799883265636216261695697736740901382166799578836854437077602613079752225949780763842199756302572969260494233923961048470092014969241169898226520322 (-155373685678792498219917/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_19 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687583657425855189781673223792657750391836719944803075576147994424072797871187789348659143206788277676103026591217702825857232786072414503389236949104877951305171736264448890579490846092933724911012407477467826997066688006371280669003874540130562 (-62137089637057603923/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_20 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688322713056786638625181870998773960452703533702154515448098849784728875467531477029486905106353029733405820517576471888255281902269329896517846567168804041939480589095461266406076047128680032328355618818789506450647945868780025329152822405697799 (-155373857086476637611309/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_21 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687636089898719842454062963983379018231118899054946906387794665515982899989061376128046875287336910002526526275279185106240917866338214620330483669487825790879408470791248542026948646220439326467394450567326074777864975814406555212416887823732999 (-621379723184053559992647/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0600_22 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3685317704630587896778867987947694669281987654925079873146761036066421719920182197211766408640455837391701904255126764150791444235067316361728712572840091597830063874552874077751895404830100685864484869003288872036687913204064389161313614699892996 (-620989065821061491762589/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0600 : ChartTree 144 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0600_0)
              (.leaf leaf_relativeHlawka330Band0Box0600_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0600_2)
              (.leaf leaf_relativeHlawka330Band0Box0600_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0600_4)
            (.leaf leaf_relativeHlawka330Band0Box0600_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0600_6)
            (.leaf leaf_relativeHlawka330Band0Box0600_7))
          (.leaf leaf_relativeHlawka330Band0Box0600_8)))
      (.leaf leaf_relativeHlawka330Band0Box0600_9))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0600_10)
              (.leaf leaf_relativeHlawka330Band0Box0600_11))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0600_12)
              (.leaf leaf_relativeHlawka330Band0Box0600_13)))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0600_14)
              (.leaf leaf_relativeHlawka330Band0Box0600_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0600_16)
              (.leaf leaf_relativeHlawka330Band0Box0600_17))))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0600_18)
            (.leaf leaf_relativeHlawka330Band0Box0600_19))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0600_20)
            (.leaf leaf_relativeHlawka330Band0Box0600_21))))
      (.leaf leaf_relativeHlawka330Band0Box0600_22))

private def supportIndex_relativeHlawka330Band0Box0600 {n : ℕ} (start : ℕ) (h : start+n≤144)
    (j : Fin n) : Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0600_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0600.support (supportIndex_relativeHlawka330Band0Box0600 0 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0600_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0600.support (supportIndex_relativeHlawka330Band0Box0600 64 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0600_through144 : ∀ j : Fin 16, ((model_relativeHlawka330Band0Box0600.support (supportIndex_relativeHlawka330Band0Box0600 128 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0600 : ∀ j, ((model_relativeHlawka330Band0Box0600.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0600 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0600_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0600 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0600_through128 a
    rwa [hEq] at hValid
  by_cases ht144 : j.val<144
  · let a : Fin 16 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0600 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0600_through144 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0600_0_valid : leaf_relativeHlawka330Band0Box0600_0.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0600_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_1_valid : leaf_relativeHlawka330Band0Box0600_1.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0600_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_2_valid : leaf_relativeHlawka330Band0Box0600_2.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0600_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_3_valid : leaf_relativeHlawka330Band0Box0600_3.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0600_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_4_valid : leaf_relativeHlawka330Band0Box0600_4.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0600_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_5_valid : leaf_relativeHlawka330Band0Box0600_5.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0600_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_6_valid : leaf_relativeHlawka330Band0Box0600_6.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0600_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_7_valid : leaf_relativeHlawka330Band0Box0600_7.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0600_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_8_valid : leaf_relativeHlawka330Band0Box0600_8.Valid model_relativeHlawka330Band0Box0600 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0600_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_9_valid : leaf_relativeHlawka330Band0Box0600_9.Valid model_relativeHlawka330Band0Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0600_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_10_valid : leaf_relativeHlawka330Band0Box0600_10.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0600_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_11_valid : leaf_relativeHlawka330Band0Box0600_11.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0600_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_12_valid : leaf_relativeHlawka330Band0Box0600_12.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0600_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_13_valid : leaf_relativeHlawka330Band0Box0600_13.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0600_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_14_valid : leaf_relativeHlawka330Band0Box0600_14.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0600_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_15_valid : leaf_relativeHlawka330Band0Box0600_15.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0600_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_16_valid : leaf_relativeHlawka330Band0Box0600_16.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0600_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_17_valid : leaf_relativeHlawka330Band0Box0600_17.Valid model_relativeHlawka330Band0Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0600_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_18_valid : leaf_relativeHlawka330Band0Box0600_18.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0600_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_19_valid : leaf_relativeHlawka330Band0Box0600_19.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0600_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_20_valid : leaf_relativeHlawka330Band0Box0600_20.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0600_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_21_valid : leaf_relativeHlawka330Band0Box0600_21.Valid model_relativeHlawka330Band0Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0600_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0600_22_valid : leaf_relativeHlawka330Band0Box0600_22.Valid model_relativeHlawka330Band0Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0600_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0600 : tree_relativeHlawka330Band0Box0600.Valid model_relativeHlawka330Band0Box0600 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0600_0_valid,leaf_relativeHlawka330Band0Box0600_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0600_2_valid,leaf_relativeHlawka330Band0Box0600_3_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0600_4_valid,leaf_relativeHlawka330Band0Box0600_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0600_6_valid,leaf_relativeHlawka330Band0Box0600_7_valid⟩,leaf_relativeHlawka330Band0Box0600_8_valid⟩⟩,leaf_relativeHlawka330Band0Box0600_9_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0600_10_valid,leaf_relativeHlawka330Band0Box0600_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0600_12_valid,leaf_relativeHlawka330Band0Box0600_13_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0600_14_valid,leaf_relativeHlawka330Band0Box0600_15_valid⟩,⟨leaf_relativeHlawka330Band0Box0600_16_valid,leaf_relativeHlawka330Band0Box0600_17_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0600_18_valid,leaf_relativeHlawka330Band0Box0600_19_valid⟩,⟨leaf_relativeHlawka330Band0Box0600_20_valid,leaf_relativeHlawka330Band0Box0600_21_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0600_22_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0600 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0600.orders model_relativeHlawka330Band0Box0600.signs := by
    simpa only [model_relativeHlawka330Band0Box0600,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0600.orders model_relativeHlawka330Band0Box0600.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0600.orders model_relativeHlawka330Band0Box0600.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0600.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0600_0_valid
    · exact cap_relativeHlawka330Band0Box0600_1_valid
    · exact cap_relativeHlawka330Band0Box0600_2_valid
    · exact cap_relativeHlawka330Band0Box0600_3_valid
    · exact cap_relativeHlawka330Band0Box0600_4_valid
    · exact cap_relativeHlawka330Band0Box0600_5_valid
    · exact cap_relativeHlawka330Band0Box0600_6_valid
    · exact cap_relativeHlawka330Band0Box0600_7_valid
  have hExtra : model_relativeHlawka330Band0Box0600.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0600.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0600,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0600.signs i (model_relativeHlawka330Band0Box0600.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0600 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0600,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0600 valid_relativeHlawka330Band0Box0600
private def cap_relativeHlawka330Band0Box0601_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0601_4_valid : cap_relativeHlawka330Band0Box0601_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0601_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0601 : ChartReplay 64 55 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 42347975815230831769486066139860433389798734182730990765604709950675845544563156684700557659901230491202725848010390742117706566915723993979802690094590781833249875078223862369315397290678460369713475885289083633504520699485105449991405523397760529696859636244725736918392612162570793035620370878327097895319138374575196921544218423363740253685293196275687378062445873307717857377551460525429633497740750364977695900280964790893118412204853559675422328380018022764733223471604704435701745469949367723901718649749343164647648576198594072819585555855060479470751899940539753686481866178114527408920092286434147588902871978820962771937583433933595262018909565536463748852277681750820533192589644539039587231328131070530408523686747182613372963036220646153948502170614593715628667850119800094686626094514135076448159164107504506767986871090704502384641998188804614703754522614460563314878944351052096858252638185424822128450767654588150977626838752841648940629901784759521151024828913108590631938251267775921763922642544980186283450345638642927241340428064255372080228930319002551866338901362761473709588249419137914652631456325037336332008810689972540908639246289838072848992273942812598155133455571141072354538646455206094982498328691255877158754403206875272103742953126449921540498136110790623176316713114095694985245459141690782331449585453523315578737370686454759060423322086396545338836624267808808981592152327058311907203 j.val
  caps := ![cap_relativeHlawka330Band0Box0600_3,cap_relativeHlawka330Band0Box0600_0,cap_relativeHlawka330Band0Box0600_2,cap_relativeHlawka330Band0Box0600_4,cap_relativeHlawka330Band0Box0601_4,cap_relativeHlawka330Band0Box0600_5,cap_relativeHlawka330Band0Box0600_6,cap_relativeHlawka330Band0Box0600_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0601_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3687300136577801118115784545874887676823285565367207102112714321472843298307986382720748127841208754210098521638849388275725892392780420918767492294042530471183420345443077554674769043502256167503390011558163995373502900706477573539010924948689152 (-621323137114782654067743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3686891486271404089529396730403549030458708806111877422117505825936314470772242464488353448381471730662504877218092980759886079883387343209763090059331923453104892648998208354200477580948081744079494215451152798508104281717880776689776875701211392 (-621254251604765454937411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3674136434210040667480442695506368855330896276034249345212085453231569838930564116755685281150913931540976715129104985774966431810682494592349522106399331196346055586953722473285408615652408794290418520097136250642145450147999833256859610545934464 (-309552494299406791562589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3686898727318327378380295998569096209915250002002254432831968258230363355087829264607588986451526053734484459945754045283691227743132179807284877160283303584593224361380784400461554982452909753204886631618516463529710401345344104178581197557010693 (-621255485030590120072589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3687418285458533708059937753681449570293166250035737981748375777125821447018004881838032004209251772709414725263189812571338754503753854391934280661589236163346836671652123683334573241798462861064455079245919052493246067225167759883249591807840512 (-621343020599822707702589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3686730464141623109431807540899338015361854497848862805568275660581206914641595971149497351145096353954281916253377255464487062986264911667240613190736218850686097444347056132404479838168257008983510545602164754831231268678145750812461004766777600 (-62122713001421688484961/14630000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3686565561019065920199231351250422511514951350732174965122512400384841725466943035041219497821645078929075655683520762589417267158418751554599666354228544734669832092016590670367096257306881152906298132192326718220439178454290616101030900719096064 (-621199341000248778822589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3685778631128260898984544664080762650668993735284056740140268575758843363752034844437575388256776049922094764990068723658043977393114505003027606962150056169499496077127449164323451850008019990369201949712637649860332775891233378395328048509341824 (-310533370188989887992589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3688327010800463806411724882120979324981569307244390154595619974678544496771568523255089554265296463613153661872269170884768940545536407847354051436625595332257897119400971761394735983338553036296884631327841994459293541584786594356946126857507072 (-621496148042631945007767/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0601_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3684702918909263035862401580727481295447046835710115026388061464813158753139435985208004863372805697113065899345915631036579541330518458244129418290814318047765537508747362874230571894868925286361901137014551139732698039565270698062519641760264320 (-620885478252717479447411/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0601 : ChartTree 55 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0601_0)
          (.leaf leaf_relativeHlawka330Band0Box0601_1))
        (.leaf leaf_relativeHlawka330Band0Box0601_2))
      (.leaf leaf_relativeHlawka330Band0Box0601_3))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0601_4)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0601_5)
            (.leaf leaf_relativeHlawka330Band0Box0601_6)))
        (.leaf leaf_relativeHlawka330Band0Box0601_7))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0601_8)
        (.leaf leaf_relativeHlawka330Band0Box0601_9)))

private theorem support_relativeHlawka330Band0Box0601 : ∀ j, ((model_relativeHlawka330Band0Box0601.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0601_0_valid : leaf_relativeHlawka330Band0Box0601_0.Valid model_relativeHlawka330Band0Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0601_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_1_valid : leaf_relativeHlawka330Band0Box0601_1.Valid model_relativeHlawka330Band0Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0601_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_2_valid : leaf_relativeHlawka330Band0Box0601_2.Valid model_relativeHlawka330Band0Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0601_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_3_valid : leaf_relativeHlawka330Band0Box0601_3.Valid model_relativeHlawka330Band0Box0601 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0601_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_4_valid : leaf_relativeHlawka330Band0Box0601_4.Valid model_relativeHlawka330Band0Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0601_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_5_valid : leaf_relativeHlawka330Band0Box0601_5.Valid model_relativeHlawka330Band0Box0601 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0601_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_6_valid : leaf_relativeHlawka330Band0Box0601_6.Valid model_relativeHlawka330Band0Box0601 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0601_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_7_valid : leaf_relativeHlawka330Band0Box0601_7.Valid model_relativeHlawka330Band0Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0601_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_8_valid : leaf_relativeHlawka330Band0Box0601_8.Valid model_relativeHlawka330Band0Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0601_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0601_9_valid : leaf_relativeHlawka330Band0Box0601_9.Valid model_relativeHlawka330Band0Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0601_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0601 : tree_relativeHlawka330Band0Box0601.Valid model_relativeHlawka330Band0Box0601 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0601_0_valid,leaf_relativeHlawka330Band0Box0601_1_valid⟩,leaf_relativeHlawka330Band0Box0601_2_valid⟩,leaf_relativeHlawka330Band0Box0601_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0601_4_valid,⟨leaf_relativeHlawka330Band0Box0601_5_valid,leaf_relativeHlawka330Band0Box0601_6_valid⟩⟩,leaf_relativeHlawka330Band0Box0601_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0601_8_valid,leaf_relativeHlawka330Band0Box0601_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0601 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0601.orders model_relativeHlawka330Band0Box0601.signs := by
    simpa only [model_relativeHlawka330Band0Box0601,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0601.orders model_relativeHlawka330Band0Box0601.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0601.orders model_relativeHlawka330Band0Box0601.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0601.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0600_3_valid
    · exact cap_relativeHlawka330Band0Box0600_0_valid
    · exact cap_relativeHlawka330Band0Box0600_2_valid
    · exact cap_relativeHlawka330Band0Box0600_4_valid
    · exact cap_relativeHlawka330Band0Box0601_4_valid
    · exact cap_relativeHlawka330Band0Box0600_5_valid
    · exact cap_relativeHlawka330Band0Box0600_6_valid
    · exact cap_relativeHlawka330Band0Box0600_7_valid
  have hExtra : model_relativeHlawka330Band0Box0601.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0601.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0601,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0601.signs i (model_relativeHlawka330Band0Box0601.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0601 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0601,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0601 valid_relativeHlawka330Band0Box0601
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0600 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0601 p ha hb X h he ht

#print axioms solution
