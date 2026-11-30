-- Prove2me | solution 1 for Hlawka330.b2r68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:17:25.594628+00:00
-- url     : https://prove2.me/submissions/ba6c5572-60b1-4ae1-a662-b546f8d0c9eb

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

def gridExponentsRelative69d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridRelative69d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative69d20n128[i.val]!⟩

theorem supportGridValidRelative69d20n128 : supportGridRelative69d20n128.Valid (69/49:ℚ) (69/49:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (55/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55852736861/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1531609855869/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305852736861/250000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305852736861/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(55/16:ℚ)) ⟨305852736861, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13765719330309/10000000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13765719330309/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(55/16:ℚ)) ⟨13765719330309, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (55/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2336333/1870000:ℚ),(397812093/187000000:ℚ),(361943/500000:ℚ),(55852736861/250000000000:ℚ),(1531609855869/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0680_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_0_valid : cap_relativeHlawka330Band2Box0680_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_1_valid : cap_relativeHlawka330Band2Box0680_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_1) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_2_valid : cap_relativeHlawka330Band2Box0680_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_2) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_3_valid : cap_relativeHlawka330Band2Box0680_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_4_valid : cap_relativeHlawka330Band2Box0680_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_5 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(33783/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_5_valid : cap_relativeHlawka330Band2Box0680_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_5) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9976900134231/10000000000000:ℚ),(1106903/100000000:ℚ),(1106903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_6_valid : cap_relativeHlawka330Band2Box0680_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_6) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_7 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999067651649/5000000000000:ℚ),(66427/20000000:ℚ),(3659/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_7_valid : cap_relativeHlawka330Band2Box0680_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_7) (p:=(55/16:ℚ)) (caps:=![⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_8 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999067651649/5000000000000:ℚ),(66427/20000000:ℚ),(16891/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_8_valid : cap_relativeHlawka330Band2Box0680_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_8) (p:=(55/16:ℚ)) (caps:=![⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(9980197196731/10000000000000:ℚ),(1106903/100000000:ℚ),(421569/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_9_valid : cap_relativeHlawka330Band2Box0680_9.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_9) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(5/32:ℚ),(3/16:ℚ)⟩,⟨(2492990846219/2500000000000:ℚ),(553097/50000000:ℚ),(1370669/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_10_valid : cap_relativeHlawka330Band2Box0680_10.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_10) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_11 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998931696399/10000000000000:ℚ),(25589/12500000:ℚ),(16891/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_11_valid : cap_relativeHlawka330Band2Box0680_11.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_11) (p:=(55/16:ℚ)) (caps:=![⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(182823189/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(182823189/625000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_12 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996270807041/10000000000000:ℚ),(166059/50000000:ℚ),(166059/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_12_valid : cap_relativeHlawka330Band2Box0680_12.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_12) (p:=(55/16:ℚ)) (caps:=![⟨(725834421/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_13 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(9983494257703/10000000000000:ℚ),(421569/50000000:ℚ),(421569/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_13_valid : cap_relativeHlawka330Band2Box0680_13.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_13) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_14 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999654251697/1000000000000:ℚ),(229779/50000000:ℚ),(2111/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_14_valid : cap_relativeHlawka330Band2Box0680_14.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_14) (p:=(55/16:ℚ)) (caps:=![⟨(182823189/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(182823189/625000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_15 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(5/32:ℚ),(3/16:ℚ)⟩,⟨(623453646711/625000000000:ℚ),(842597/100000000:ℚ),(1370669/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_15_valid : cap_relativeHlawka330Band2Box0680_15.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_15) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_16 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2492990846219/2500000000000:ℚ),(1370669/100000000:ℚ),(553097/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_16_valid : cap_relativeHlawka330Band2Box0680_16.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_16) (p:=(55/16:ℚ)) (caps:=![⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_17 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9951201246731/10000000000000:ℚ),(552521/50000000:ℚ),(2478751/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_17_valid : cap_relativeHlawka330Band2Box0680_17.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_17) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_18 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485660381251/2500000000000:ℚ),(2478751/100000000:ℚ),(89491/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_18_valid : cap_relativeHlawka330Band2Box0680_18.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_18) (p:=(55/16:ℚ)) (caps:=![⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_19 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9988443007703/10000000000000:ℚ),(1107519/100000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_19_valid : cap_relativeHlawka330Band2Box0680_19.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_19) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_20 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9988443004397/10000000000000:ℚ),(1107519/100000000:ℚ),(6753/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_20_valid : cap_relativeHlawka330Band2Box0680_20.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_20) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_21 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9980197196731/10000000000000:ℚ),(421569/50000000:ℚ),(1106903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_21_valid : cap_relativeHlawka330Band2Box0680_21.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_21) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(3169143267/1000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(3169143267/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_22 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9986580058853/10000000000000:ℚ),(553731/50000000:ℚ),(6639/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_22_valid : cap_relativeHlawka330Band2Box0680_22.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_22) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_23 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9962706646731/10000000000000:ℚ),(19841/800000:ℚ),(182549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_23_valid : cap_relativeHlawka330Band2Box0680_23.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_23) (p:=(55/16:ℚ)) (caps:=![⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_24 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(623453646711/625000000000:ℚ),(1370669/100000000:ℚ),(842597/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_24_valid : cap_relativeHlawka330Band2Box0680_24.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_24) (p:=(55/16:ℚ)) (caps:=![⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_25 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9990674732041/10000000000000:ℚ),(210891/25000000:ℚ),(102299/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_25_valid : cap_relativeHlawka330Band2Box0680_25.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_25) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(182823189/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_26 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4998271257899/5000000000000:ℚ),(229779/50000000:ℚ),(1247/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_26_valid : cap_relativeHlawka330Band2Box0680_26.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_26) (p:=(55/16:ℚ)) (caps:=![⟨(182823189/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(182823189/625000000000:ℚ),(8374463/1250000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(8374463/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_27 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(999637040447/1000000000000:ℚ),(114889/25000000:ℚ),(61317/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_27_valid : cap_relativeHlawka330Band2Box0680_27.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_27) (p:=(55/16:ℚ)) (caps:=![⟨(182823189/625000000000:ℚ),(8374463/1250000000000:ℚ)⟩,⟨(182823189/625000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(8374463/1250000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_28 : RectangleCap := ⟨⟨(1/8:ℚ),(9/64:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(19969820991737/20000000000000:ℚ),(729839/100000000:ℚ),(421569/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_28_valid : cap_relativeHlawka330Band2Box0680_28.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_28) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(11788674207/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(11788674207/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_29 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(2495431725139/2500000000000:ℚ),(239109/25000000:ℚ),(105363/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_29_valid : cap_relativeHlawka330Band2Box0680_29.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_29) (p:=(55/16:ℚ)) (caps:=![⟨(11788674207/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(11788674207/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(16933874603/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_30 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9988288523209/10000000000000:ℚ),(105429/12500000:ℚ),(459303/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_30_valid : cap_relativeHlawka330Band2Box0680_30.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_30) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_31 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2495408321219/2500000000000:ℚ),(1371361/100000000:ℚ),(331737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_31_valid : cap_relativeHlawka330Band2Box0680_31.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_31) (p:=(55/16:ℚ)) (caps:=![⟨(16933874603/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_32 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968326084231/10000000000000:ℚ),(1106903/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_32_valid : cap_relativeHlawka330Band2Box0680_32.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_32) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_33 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4995870951963/5000000000000:ℚ),(843607/100000000:ℚ),(6753/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_33_valid : cap_relativeHlawka330Band2Box0680_33.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_33) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_34 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9983494654397/10000000000000:ℚ),(1371431/100000000:ℚ),(33743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_34_valid : cap_relativeHlawka330Band2Box0680_34.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_34) (p:=(55/16:ℚ)) (caps:=![⟨(16933874603/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_35 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9982428729459/10000000000000:ℚ),(1371361/100000000:ℚ),(102233/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_35_valid : cap_relativeHlawka330Band2Box0680_35.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_35) (p:=(55/16:ℚ)) (caps:=![⟨(16933874603/10000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(16933874603/10000000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(182823189/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_36 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9984990296711/10000000000000:ℚ),(110729/10000000:ℚ),(459303/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_36_valid : cap_relativeHlawka330Band2Box0680_36.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_36) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(182823189/625000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_37 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_37_valid : cap_relativeHlawka330Band2Box0680_37.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_37) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_38 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_38_valid : cap_relativeHlawka330Band2Box0680_38.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_38) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0680_39 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0680_39_valid : cap_relativeHlawka330Band2Box0680_39.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0680_39) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0680 : ChartReplay 128 297 40 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 446592353802153228510250569103095065205552279797651825726672512833885007631517978526933770561593721206987198924665302356428807802611030424156183494031204754189322504658212860024533114697344402831839255288520148382446007762283190791127594541071348095025226806554011255201759596534026425141316309701240556462110963510134714751100462650967510969510704403390913187460842698692807937899592316199062859239369832394370118690542069413941277058421985497408308150523417158876528461759756343622420205037518117628880491968019549330979616465033087928118057886785694663414595202268001831766688554034307243045667734736461598138611320156028887537272137060127194022860005090474676431840552773770323118004394772483539571514043270230175667788540251591546336329061485582160699222735732669057148160509482511396105845906217543921424092034066763295734853050950983151482945392008598024588762263861527894169014615338489695629419252933836623147066864509547880401855336251607990335775922744816019782898073056524521508425207869179796900740974285014903283844753997067832219887231927158853705436910265687182111467808408154868765238852258357146352105816231868831392944214838857223816704460100376570849166573334127112995193551254671875584634752219950947998709124320758310311185727792754685180590586728193202162531737375321018643916672655272579255311073126266655695538995040069747062692055569254453531833423705499191291371270943907830634244022929318213446094633126490207039230676506063129795114401449971953568254414007068382993314998632279161798703808607434951960127764277748612191318073725826191985284856183945106447246822851622609269558842402992562629780328375829147216061726328609991813605826504231467348111889752249205664347283879739230775244824457459523001159423823252446069271702361721689936717702172499294824004995405512188550201421622732849062749909390545500486013437310145658644730359176825136390499534691806322996369986622479073488956764360931179539351725642128777363883724346422005627191083233488282890504494107405545842259514086290355775213133395867423704829058887296970183821373819454582096713859148549529206477362193921822143985452134385289345298996341245796102465227725137541736692042769476456106382264004506421690215308780816561835867632628799799874860255957527393770282850430908317632880289091927753506334232533665839166452813458989868659007749152163392072775029546677768899083239128429082131598558966841698494421243023831220738905253270173190866224767126980376932235542801634364907720087366320147473741882609831625148371889881804954004773674676113474060638356858200196322895457318798846684736163572234922808649476462930890806285453030206781661621370980910018296366204871334494664002414975742273522416528296802520195391622560042477614582743269627481535881273203141216680968652186341473966538441833882932707999238575800850556266428381232182934771657412102540714900742784501973218026435382995669344677600931560636857763288265215733699392376309116984711093162457022500626599669005676626083099796377796320780671125328213296415901671796324288839326701641020011940229158074287494590991768527939428502687119094562227602438272454211116742385700869627625347602058935885979296889939605050449315637402136850823529925789405954950419404709959513783005421829507428079159781659278272899362076068009271900580599772669750378262170029415465915639676085436125274623855142945950333666214796226332298674093405770605333270299562000274707920518557777801414955622364752021146767074511449194253638150769756072793086006128871369157537323473197426737038027890931488096628988365839165652253501638491776072200589890497169081622549956351906100898620962001183402953676269575700834927061536387320591392461298020098404538239553695603661198502819597452556310689498175854418186913325860115074573829080519281227844806136505484885953537073293894774081336752974703859338422754012412454422947252168316556147419594236468373550783783065168405064053973587822863640373993055072112809685552408386407141755492829595873374102325345511369436204925821145728871775236989521321651661471016908480721795595874622873043674106895669002068184679168993822464476965689777598037322115715341929134314116875302184845542414387363404093476537550211108220965550578111551001101364680061572211398116923508093098588323346277114219799763128523181683733358722738372998070461024518019656642862393390066176968216105562731173665003495760409315467634995283070392346373234468155402809759295928568890729277848810417922771542237777697828579211708157220869572128213636523070904936725089336235771410360134119316879948970990837403576034285756926493193679400252354113477778966641934656131226110342877693993685625001827043023557239081238175509402885889682455316321560450281425337713466355051937512010027615918028601719486626746476607935332693047710588738964085997426383155615650099736140094360610229357272883807614299944004256268624270701405678255269901378776585314899925311172935668611751628769216313370788969464397941152544915886866694173487432382345031191358715577312408262842481430856812455211673197354595621637592382887066416793771221184862994377187168691208204485854656598748741080764060359207750800607641250284600025689304296480907296814467521322306165948093394553751401090511160937107811020702161929622365509709592616371688193197072115904611983086731716207826799000265936975793798799465133972939701424771630123716405636334315449398275925373947596791760790946827488531890587582903908974717482346257262418060951754796652144213886866964509443693734443287498268860702175047553669855182893177257831388975123920167074382703411897857175156400269461272451532219666227393118781002392224132433301781632949867201324862101266525578077091707652074705493082753333493715169463591034931822798503442676668735883717680158318602957562427994121459388930038361166387280303591412284107708232473549886341127259820839761695325344832139218675269209998473951983210016312136588209951709910575665193883297063021864130103271569467289576415667832245000630396996595662248984065932409763733522386654285003290494970086918144343700270620287248637600355218513690620589896336659011042543275126395460952999944680740904607617437444071187219483574886864636586051984209806155560321391024822885316137790639361148036673672417824246996401974936466584454819949482651814034858190108771624953906997831700548199238156638091358382612569387663243970626756255167765050668814460791709532343614905594142554903779617131395909313233740467106004052030572394518089203937272660104049162684850595928239445768816058294732604190353933902093214998242269098298029247781755555789763179212041851285628370650920460028419669369260375389096034644605153489917774724065541254511130946669768067894808798660860607925521917885878833592536329275227087961652118127741138265084820476527436285112041416156883009292181527848883512373643901073825426584869142618232129908311711186673728872913037443650022728142421535636476959811405312465536094939596160326982546060495545512990592579983341253179175229074943147973455774946029133709748039760769199674941488576167688908994527340192382519437529005264541469874258500786542190405315851557785039998421319331589505204772241060713502189273392689252252288752039935364667303690636294386655404865765905870167125621662538260394115224690574622617763774324897461364148082996476841434363062273098350365269943515968772452368429598858200351167612603366023009649345187548872570503109636533966500980470937923782994704600320042225481981972552398092265316565551776868815293423625059704206344492912938525979204768475043208804337326384610558071697639391423556605474070916051132344448242845294071352417655074478743224308499900196217006314572976895447750388493722418863946784333206532590741542767420462363910178502682649949291654373 j.val
  caps := ![cap_relativeHlawka330Band2Box0680_0,cap_relativeHlawka330Band2Box0680_1,cap_relativeHlawka330Band2Box0680_2,cap_relativeHlawka330Band2Box0680_3,cap_relativeHlawka330Band2Box0680_4,cap_relativeHlawka330Band2Box0680_5,cap_relativeHlawka330Band2Box0680_6,cap_relativeHlawka330Band2Box0680_7,cap_relativeHlawka330Band2Box0680_8,cap_relativeHlawka330Band2Box0680_9,cap_relativeHlawka330Band2Box0680_10,cap_relativeHlawka330Band2Box0680_11,cap_relativeHlawka330Band2Box0680_12,cap_relativeHlawka330Band2Box0680_13,cap_relativeHlawka330Band2Box0680_14,cap_relativeHlawka330Band2Box0680_15,cap_relativeHlawka330Band2Box0680_16,cap_relativeHlawka330Band2Box0680_17,cap_relativeHlawka330Band2Box0680_18,cap_relativeHlawka330Band2Box0680_19,cap_relativeHlawka330Band2Box0680_20,cap_relativeHlawka330Band2Box0680_21,cap_relativeHlawka330Band2Box0680_22,cap_relativeHlawka330Band2Box0680_23,cap_relativeHlawka330Band2Box0680_24,cap_relativeHlawka330Band2Box0680_25,cap_relativeHlawka330Band2Box0680_26,cap_relativeHlawka330Band2Box0680_27,cap_relativeHlawka330Band2Box0680_28,cap_relativeHlawka330Band2Box0680_29,cap_relativeHlawka330Band2Box0680_30,cap_relativeHlawka330Band2Box0680_31,cap_relativeHlawka330Band2Box0680_32,cap_relativeHlawka330Band2Box0680_33,cap_relativeHlawka330Band2Box0680_34,cap_relativeHlawka330Band2Box0680_35,cap_relativeHlawka330Band2Box0680_36,cap_relativeHlawka330Band2Box0680_37,cap_relativeHlawka330Band2Box0680_38,cap_relativeHlawka330Band2Box0680_39]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0680_0 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903643526242479593926946199873541500700460442441902980531126519488800545869375020655762892324336366805226057599676431937507593114278550558397294499486732417998835726797227707557795940908143520397845922142583116038790857868847800132713975903658240 (-105096068134694753318799/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_1 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903643291820097227990406193308180218029336255292531639660234688174033575431759182486541941136410756916161392365301033664174943688546619444455717877386825149172094228946527146918457115465778007659393163215111022878003080525352019360459258601120000 (-210192125884981538940483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_2 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903489979582003939454144999256616287762187934430620041963442879635180643917683866180656074928185722478409438863062997982861621475669602289646545397557098591663031939751938221380886629110439060142223830108278872020379831047828670974150163195744384 (-105091934883193413172933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_3 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903489745159621533477691508479992633472608867307360159643948080739103072849611424106228410265067705870502654769667406354204235407331465889278945546025054225154883529498731149780379285484253789204943300992882262244189474822138328053355475953250432 (-26272982539546143024171/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_4 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903664494022239760130004070026971833853519157112348218568802078767950640539169894256578464132311069003620017936658099271501567311378928376073961895856622590047826242402725522801668607341949397122194087493052514980562157146710638873982465320919296 (-210193269451742515140483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_5 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903664311693719902447500036756484727793673118092301052823954697252148042505833211410687655805497375320168349416702727209115862539970288410984202376229592296278091246138625747988102641861437013909755618833354908095119864081283473073853857049059584 (-1642134831782388223581/365234375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_6 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903554654112616375493026082429050937184993583495438561801662988254613857906668343791758030415765818455713926276015112962233333370009887745162122682383325671072283297630865882143056609913400451344424247827656699020854256654438178155433694168850689 (-13136710038515563966773/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_7 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903554497831028209872439642904048211699624701287681095470208140120383935692521462493056899242628800309733456717338980324375752529068291547482653489294028559128821599618809907015193354273546800205525593259156106284004519817453327744658127948587265 (-210187345138933128521253/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_8 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3892866035352160921215476810768210764880389977107435701829868121993417758850136540401422525681605869095172502372040755276763399608802466590458262735792036205790126002578037722720147460215036199411423649317784654850143677632489257310246039239610498 (-104805911486752473063729/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_9 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903644411838146644109910589241419791100993616098165859997309664666215433188210271399124952758314566846934024542816008230013683746344009177685798947453127581779063049781275947775684310879791381459198674306290666803097114878840585517933531055497472 (-210192188077113559169617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_10 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903489849347346652704063334451073406445024738114448357470907066108480802631736454077476737890437539495106165281788565586575923970511846406020243641088390480132710914919923102073516659113228225289488550373544129227432872347018958453841018658865280 (-26272982920435111992921/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_11 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903664598209964593990316607585265989694948536984569465783682911035269841609880912115587114673498490745778679813216886120208969179670425411189195539256654488384866541029824827187550493754200931296155468713062072623917978929271116434235245964271872 (-6568539806921421116199/1460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_12 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903556998336440674728467683020129965137518472911217141543836953625186487041616368899009083220622289914432850165563801653638431020656723684784918037635134088926083566447468757754131511140797106999985375087191100248327131942241735925360161770152193 (-105093740557766031286251/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_13 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901235383248817956297283811519443107562386643558726567236869669369408323075056779333004242564145797051133398664907116937382321454171255238286454956969311745488764509268949575143862997869551882863103627332993715717836951686889487428740675089703168 (-210062472227029044795893/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_14 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901416409421897861756435781079054864592376842933380179170466352085309616920856540934885860902754722964250520550631887383739643333048713158417914720994846579562184084357771504655890310902677947468003728173706143375596237095612623217706891762778241 (-210072219422697583341759/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_15 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903768603606958751887403344871498904257579349896314586651627084367941909822905962148421657075339462673265894630936318096003928425281748179184464814839765149732337249940938526649833802359871375630143857349693320084328705013385115670160553683689736 (-105099437915683486210433/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_16 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902833909474444051112491552419752674255016445207935307580217514188944456512863210202112846408556887203388073495921472380492074871839165097140607071987933864056635788438210584812708805067247297336760754393052037931920177823535760634740997271138433 (-52537135891344973497933/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_17 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903134100358579971441815127413062332535406832350497344607851368972602534054520060338729871074063536027358977336643885870377572588839682931101463803216911265557733257840585460410606490602680404629012438935621079631582901610315001240981737717256321 (-210164710417958876788731/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_18 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903786471801884901199142635359975146052841678826835730496719704887731138510587871664524718831847875998581288646321903501880609439969074704514181519216242705814612714340182690097411250662963574900717047929128588264896780936710698622049260819423502 (-105099918359511182807769/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_19 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902854252127850065055809961578994099208612501840297189461592853438128119862080134106125760818255582444432806860701860100342002453900401919523956935226755700690313469821443191824393655202311892634798059432259938332090134333022575070466650963157121 (-42029928089120500830531/9350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_20 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902992509239606798929673717085438441485206446366083482605732185099636227515974637529242475637641624091899124146729353246549635893301617368291780850630339434299492148151251043315311651157757727715820950889185009018188730587458844912388334929678465 (-210157089073328856269289/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_21 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903349352199491364362593347102923265081172536539997733561310818890631288630555679729531640475648325976252926082568723942970620721755379974525687083358356951600713837079895552276869854948765061943495407789997564835236447294709347301786175750975618 (-21017630015719988493969/4675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_22 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3898823645778625077283245031763330503361498980977291924378050450371053925117824094378456700907104760043132769588944214364569138692338227971790043779412328623895366790215227221463672521847412602463182675743901583362506249545620499676592008322326784 (-104966305193215719210433/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_23 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3899898758918201730127548189508624062375631190058411305737109917766134596254616568921184300536966685111550075628729387797163037095623433354992659475901810869353798097151354852246411527287106395331515695569965321527208555506487024493665931469303937 (-104995251828315634763167/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_24 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901468190721477878054092350390402092253293473525541251209691019192487346552854621205093753939631760209230542448509314333509144487633381209629854850284545930422714182540450422684170584066324256964025933024544678190045960394320751256861308437897491 (-26259377110220981913393/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_25 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903746958606983120468161372978134123550972644718648466590907396190264535244871045240942052463195204717117005479059620460708305251887295713232079529869086072526396709877765169014603842749443771620179424434576954838793887743250011958268162976751892 (-105098854354881131756421/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_26 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902982689546477564881935609235773927222721492729398239032044135713759957747376273169078099714195613067523689429611929681062626251757484566341001760518783836503983339667022247695598492645617565664676385813121473299124457924283603839615591092035860 (-210156556846953177604941/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_27 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903039914654715465784700329987689118196164944342256798884947564322678313111164296742479646628737828880693364446146925458634931876280782954151730264182814555302134217961488567105641616455138191808145052738193328233416439160725686863574580950724738 (-52539909280385043598957/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_28 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903758419256789570563705882076036810060890334282916588463183335556143382337878451142962557725207658133567902382865698675736857957958255838710411173304245787354064256073574090364917906532015694960602404863280702163132827602947305754858068688314496 (-210198326416588472959497/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_29 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902912597254137835125952000331223639839159270626384767093290175567379603442821216189609050257853483854964571553869205959798969374768159751826581195323808117365445455209950469066383752823142719280744235592025899732386300710674652679012252500074772 (-105076391658187105393119/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_30 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903051192976002626256532296808547397854492806542686783973512164202191832153015607605411731486187447274519654616337937858745455497266743546314040077411721988137473633094172447836205916585198665641495284626983817481609573501595119845061634538578196 (-105080122796685243061869/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_31 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903212501622029595602441673185495477820115293922996045138244294394704963979235250184373344454888061570304560869222038425424138942078975532787407943328042791519785025109405487969185924410450478251994967065123242870158796954061110423972306597798018 (-210168930817534731870801/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_32 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901224677960020860225547841209165920645906436551683531942758957877151754303791826624611322938660157201087827302481630942214708966212257988611860461424888621152734718751324859385153274159819028224066394581813440029063949303661761718777407891157120 (-210061895690409769283393/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_33 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3899042023251301971246258956005821470772950832662590582257347851512624930177247053755679160253429812049111002572384672021636828987670633277389362332796793686007261415202094683996006857229406682856847751184275925271652166651621993523904465700626689 (-209944369105980485033393/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_34 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901313810559198298164870408297433490780887340183385359288796235747566428908263096440326335237442452166171072196544443567292204008984461302017472263296281055167515884145533230358341074357451238366125635099906016493057179150350121113128518838362369 (-42013339832767666645017/9350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_35 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902050365684717357347533350055199198802140446104935741124243346221240665672265379461255528428723403765079113802976265708276734190509989641959057479362655146976340723643302099203164344798838781973214175349341641246784686913758242444016936755232897 (-210106355187678451736251/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_36 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903774125556411601195908318208782738460024503494191368201501833499296897031559594236330851594784228521995089877871865975434254629096017722739294647620096425723305033665588964771394879384590759989015800911243101394149107928900314856728539656855816 (-210199172984571272329449/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_37 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902750793716414914468811310091638869268722131617294680685551815009649133773575373706692342654327022860719247986090858896371223988299428385024340086504587019203662638819446844129451306918802500397560074203338193382477808535824479191818231473901697 (-210144071289860480513307/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_38 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902885300070053326211354189560439323443844987134892909263985650349318665180440519968846025398847305996403116338853162579587703923228369548850224768761852356879701067261359329579058358220753365909559983035228738685051760085687434434329273168515201 (-105075657949649758460433/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_39 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903097452326131088024105963097420822361408077844930263465359199877013440257582454908567707218339900450906057914977677233882729518350331330210986495600433713179963702097977195613470609927003420087437932177424470386579072276574731466365289027100801 (-26270342436388152746103/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_40 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903177103842285622750270482011293891037829587460759725662275263385428880193311721110293873911021941112679866409136313460607346497822567234009899845070198908805024561980254441565443903590435231090528954677111798028231632981560151347073379652771969 (-210167024488806556588731/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_41 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903688483246038793504437730315099674175559985880249209302898938319386165059674625183278846924684730772440857965629490313381396432143700010087800122559742311948751561249132284147918187397944049118703182667717872985718575229009865116185583177977987 (-105097280217813389094207/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_42 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903769098498654946762280742416336293877697115331001453739330581435196666062397278148413085621698741747655707996512743436058798706314031123486803586009049712145963082084777619421468519823692139377334835662432384010058268736333168132899922354086171 (-420397801765385701531803/93500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_43 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903732450466205384517759722368898366211499334280208676440465126596943944256982592102420309745690544544766837163567395434551903574524758163330884857314393805972433879524903157663901134299117978208788609170069246264083842935821996575452019492888859 (-210196932950746798801839/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_44 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903322002921544006365716457268000059624862430912328993786797868948750730056084859237732888306807976733054130705896102664934762255240559054227779214912080064835798151033952127450524191793667015439702185800016577541919269488350471719554834966749448 (-21017482672355370722757/4675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_45 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903133501279158093647441224431541225862148101490824988659890753931347410346265183725208387444823306953520906425206581569994662329887722868791494027757620945448287110255029443671710690815070279538865986658508183212899956624551777806013819400986888 (-210164676517814437032609/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_46 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903106646892907375633672517374240359397365175061985268734742925157249770361336819412223558653176841612284194828324324097691780289201424801767043405034356858658399499410452538041168398781052031683304901216745241618218421622687524488795620241809672 (-210163237703510581879659/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_47 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903245320755566177571900007415229815394825713462262921691169015126634076758349358665357919834960417635649092175544110933488263502450377820978606056964093209292346642028252727678018397800079190277641332517838487814268703415039901211078839265370376 (-210170705676685058746293/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_48 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903282593914368442326748949175153636407135172199911422217502103741801088299302259992738039464101400334246483880686901785739893106443648678974149208783668512361582453751763426123474246749932830181452318461949046822083408811328423642285593244549250 (-26271588340910679764853/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_49 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3899156160904602516283378583927232495692085272783635340367877491147340017563404081219780481877746576529733714417992408477154683552260972430002913995173629597277582744965815664440107360699789956596005579645826790151045315992250383095214186120892545 (-209950515983271077336251/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_50 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902165701496861674571288481429871885310521354871985985777945374526594654122391135996054045910356714237237825975432602204194552284316972512789904612297098527906532434811171324686822579780206843586223946885468366286574186719551995865249591219593345 (-210112567349906857112527/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_51 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3900146725704924679646560807559091133593922784779369961719768069650955488617867575957441965011569332736531687958128889327421738530138198690001776679926923145993639898521323893433538412822523415596214114689550928748278524280329870599949628339138689 (-42000770809790526070017/9350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_52 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903768968263998632404839804675909240148896270184771345409085455946438260902866339634471768049888977112976057431971136122847903437215824999538778989366634004732988701310642634037829795392841865522757177215227568399261281854872192528746659978268800 (-210198895133455724829449/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_53 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903101671929013871056877506246136914147622212039512728248790101533713615545269407330389084763898029774597622680558118993872326654047378321940858853675482163725585099322205952261412337921000829967371350706611832996369800496061447020469421723853076 (-210162962709438914467441/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_54 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903241205340408281703985230548992643008427329792991693015928275419171567385160034132505093636453499397752409699687189605888616412925372616515305666101269800326166179857862327081147382180815446299085041541950378987052325504638331174741132684271892 (-210170478683614523679941/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_55 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903167492524607781437315863210205102930610032699412249281744183884242557726464363747097537609259056632692123940740248461960845015417668784942162103939385849184829040987888868843655861670437735824944372375926391305285178622561147480635448125870210 (-105083255641550571522789/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_56 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903787748101522182976625775397010611379777300621796105708198332944076613283665869191443994758059483978858447910231432795274074153655287180688861160723495971546251415972722789596895690638980274194213881470191572274169523604390805505417954094452864 (-21019990626244114763439/4675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_57 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902858680106184500336934641836481149829485100757585382122604905942890492465820997111584167797377189663201712100920547903189751697112245933159994605593876211268273277962738839742795003106101576557772066188003587430805613423001703107931158030483584 (-210149879970297396334497/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_58 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903131026820677144158125077971183688332774309238221202916179082969123261492642317371778471731312605084649382834525767678855966083491628194444606795638674627335654369606924938336844625090206314941474254585380960754969497771024211974647568756351252 (-210164544379887681992403/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_59 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903251754347616443679405800258176077137985954107819519528346167587200820549642202706989351473620507461296125219128927361351803321955612993197915416342504067403154497625881496347584237450789876166843867993893687523808844231464418313633032627159168 (-210171043359084347200887/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_60 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903178275954197962351982934541427484405160075127913779969970584182972314521670738196964397724012856236584523264676065171283718826645697229178976964951313619974094173376498894288420502550983318162918643935048176750808268455279704366449646974247188 (-210167087625394712192441/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_61 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903317574943209867416314343899795587349723410998480439057012080806225964417207737930556205334336326244387362766041101562883779704412765936676864839114747414296520751288594115150068035222412062169904737051959879917022086232319746329458959541838100 (-105087293625382201187871/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_62 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903288298192340457824580779653265002991267020504568447455147548573178577229120954579554889212868578496938707680191703009528727529960630945928794919487650314354229797242232366507224975301999844639568580521487403955061091011237554516951206560522370 (-210173018890102911166629/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_63 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901769058825830319721328108457961404683162863144016379244931784890793906488104458706016106982918741763459787540123671442260407161587434830851456123010651513022650984004584508910773303229453559636284436266837412762781265301776122441483050206208128 (-42018241856798308654761/9350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_64 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3900103565939630764122189083193358099908670828546963049918888466842890371390753507488226113580073745814479358109908567704388985536993859957124615908394692867033867572088938822689704035579921907741474413451955819081516557089824745961801763610140929 (-210001530651228161522529/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_65 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902770068445635462456169212756836249503548340376779034175824937173677149919484209886479936797552504796873711322949242163713037842699711074827205127702551629836835371274808157199255922206587744064313401976045608416276360672442606212208856525152513 (-105072554169769681611889/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_66 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3901829774222873191389667583982947724192216401496618119012524009321279688726063676668739477792061045917194485452713100013219032874679340017334684042897964200762632509070861006030795618230648139400617567494294452816054748724891323762660376747417857 (-21009447718240326037797/4675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_67 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3899719373701798944847524690560617228867162554849948865475820821697018469131771077738461814627331920220421582951477140801737015284393266841102653614796054729237750006314552453644105124966881484446529110085090299341676648442889558586237980025090178 (-104990422449870619933659/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_68 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902490584871944700463046668978067959347295069350450613275737243876027893617819048140643402380658336552021160028669537990873521466962219653330543350179042977753349500664995246292017552361084355560785170087193283638336717981911176202271730041331968 (-105065030143826974955363/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_69 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902024032237094423429671089499845887163813111237199566425672691071770746624012517402314329158140098772041531150048303939000981677946674426650509040257647222800999018652634404631720192329034713760944095053066684958067967586785982553940142573813888 (-13131558637434690796463/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_70 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3882959085002372180990308669416186913486338520224581342788252008960873184121030014109360944544097786172254745605216176192415893615593810685353416160496278858938331790786277423614304852975462901809910746653897317043807118484679388474418630443741314 (-104539191768641210121159/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_71 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903482634347355091293921126941825119002731520981330414516776392777068103000542358451991890171421380956125111634612190848556621564327752304592153186615509315799144573402351478544000116416711314841287684053705672651262172047331830064380733661094147 (-210183476959369565034477/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_72 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3902958127290187805460940719393235284063827893561852053056094266714618122557086947030988146885492100475033481238618568788900060469264856237745489461314460924551118771006403895675831441444547251842419586778549601230937415588929958965017319845634307 (-52538808755254550551467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_73 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3903268059726659436676630842056073442737310213655446745386674750253369638206243763549232274289478302436236659822258297886346542151099086996083751925444379659284213362605143307632762058271011235222380982375454271208320220798126468219152125006422275 (-26271490323316874217921/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0680_74 : ReplayLeaf 297 40 := (decodeReplayLeaf 16 3899190100056188410802750640500327055506148360619159029068454620102751592899273669955403075454346029262741470513901398182536548782349469644675375822553150774781420766933033186438288734240070796598439022629780258691301388670073671811658374307770498 (-52488086333149701686613/11687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0680 : ChartTree 297 40 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0680_0)
              (.leaf leaf_relativeHlawka330Band2Box0680_1))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0680_2)
              (.leaf leaf_relativeHlawka330Band2Box0680_3)))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0680_4)
              (.leaf leaf_relativeHlawka330Band2Box0680_5))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0680_6)
              (.leaf leaf_relativeHlawka330Band2Box0680_7))))
        (.leaf leaf_relativeHlawka330Band2Box0680_8))
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0680_9)
              (.leaf leaf_relativeHlawka330Band2Box0680_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0680_11)
              (.leaf leaf_relativeHlawka330Band2Box0680_12)))
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.split 2 true
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band2Box0680_13)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band2Box0680_14)
                      (.split 0 true
                        (.split 1 true
                          (.split 2 true
                            (.leaf leaf_relativeHlawka330Band2Box0680_15)
                            (.leaf leaf_relativeHlawka330Band2Box0680_16))
                          (.split 2 false
                            (.split 2 true
                              (.split 0 false
                                (.leaf leaf_relativeHlawka330Band2Box0680_17)
                                (.leaf leaf_relativeHlawka330Band2Box0680_18))
                              (.leaf leaf_relativeHlawka330Band2Box0680_19))
                            (.leaf leaf_relativeHlawka330Band2Box0680_20)))
                        (.leaf leaf_relativeHlawka330Band2Box0680_21))))
                  (.leaf leaf_relativeHlawka330Band2Box0680_22))
                (.leaf leaf_relativeHlawka330Band2Box0680_23))
              (.split 2 false
                (.split 2 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_relativeHlawka330Band2Box0680_24)
                      (.split 1 true
                        (.split 0 true
                          (.split 2 false
                            (.leaf leaf_relativeHlawka330Band2Box0680_25)
                            (.leaf leaf_relativeHlawka330Band2Box0680_26))
                          (.leaf leaf_relativeHlawka330Band2Box0680_27))
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.leaf leaf_relativeHlawka330Band2Box0680_28)
                              (.leaf leaf_relativeHlawka330Band2Box0680_29))
                            (.leaf leaf_relativeHlawka330Band2Box0680_30))
                          (.leaf leaf_relativeHlawka330Band2Box0680_31))))
                    (.leaf leaf_relativeHlawka330Band2Box0680_32))
                  (.leaf leaf_relativeHlawka330Band2Box0680_33))
                (.leaf leaf_relativeHlawka330Band2Box0680_34)))
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band2Box0680_35)
                      (.split 1 true
                        (.split 0 true
                          (.split 2 true
                            (.split 2 false
                              (.leaf leaf_relativeHlawka330Band2Box0680_36)
                              (.leaf leaf_relativeHlawka330Band2Box0680_37))
                            (.leaf leaf_relativeHlawka330Band2Box0680_38))
                          (.leaf leaf_relativeHlawka330Band2Box0680_39))
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.split 1 true
                                  (.split 0 false
                                    (.leaf leaf_relativeHlawka330Band2Box0680_40)
                                    (.split 0 true
                                      (.leaf leaf_relativeHlawka330Band2Box0680_41)
                                      (.split 2 false
                                        (.leaf leaf_relativeHlawka330Band2Box0680_42)
                                        (.leaf leaf_relativeHlawka330Band2Box0680_43))))
                                  (.leaf leaf_relativeHlawka330Band2Box0680_44))
                                (.leaf leaf_relativeHlawka330Band2Box0680_45))
                              (.leaf leaf_relativeHlawka330Band2Box0680_46))
                            (.leaf leaf_relativeHlawka330Band2Box0680_47))
                          (.leaf leaf_relativeHlawka330Band2Box0680_48))))
                    (.leaf leaf_relativeHlawka330Band2Box0680_49))
                  (.leaf leaf_relativeHlawka330Band2Box0680_50))
                (.leaf leaf_relativeHlawka330Band2Box0680_51))
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.split 0 false
                      (.split 1 true
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.leaf leaf_relativeHlawka330Band2Box0680_52)
                              (.leaf leaf_relativeHlawka330Band2Box0680_53))
                            (.leaf leaf_relativeHlawka330Band2Box0680_54))
                          (.leaf leaf_relativeHlawka330Band2Box0680_55))
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.split 1 true
                                (.split 1 false
                                  (.split 0 false
                                    (.leaf leaf_relativeHlawka330Band2Box0680_56)
                                    (.leaf leaf_relativeHlawka330Band2Box0680_57))
                                  (.leaf leaf_relativeHlawka330Band2Box0680_58))
                                (.leaf leaf_relativeHlawka330Band2Box0680_59))
                              (.leaf leaf_relativeHlawka330Band2Box0680_60))
                            (.leaf leaf_relativeHlawka330Band2Box0680_61))
                          (.leaf leaf_relativeHlawka330Band2Box0680_62)))
                      (.leaf leaf_relativeHlawka330Band2Box0680_63))
                    (.leaf leaf_relativeHlawka330Band2Box0680_64))
                  (.leaf leaf_relativeHlawka330Band2Box0680_65))
                (.leaf leaf_relativeHlawka330Band2Box0680_66)))))
        (.leaf leaf_relativeHlawka330Band2Box0680_67)))
    (.split 2 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0680_68)
          (.leaf leaf_relativeHlawka330Band2Box0680_69))
        (.leaf leaf_relativeHlawka330Band2Box0680_70))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0680_71)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0680_72)
            (.leaf leaf_relativeHlawka330Band2Box0680_73)))
        (.leaf leaf_relativeHlawka330Band2Box0680_74)))

private def supportIndex_relativeHlawka330Band2Box0680 {n : ℕ} (start : ℕ) (h : start+n≤297)
    (j : Fin n) : Fin 297 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0680_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0680.support (supportIndex_relativeHlawka330Band2Box0680 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0680_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0680.support (supportIndex_relativeHlawka330Band2Box0680 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0680_through192 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0680.support (supportIndex_relativeHlawka330Band2Box0680 128 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0680_through256 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0680.support (supportIndex_relativeHlawka330Band2Box0680 192 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0680_through297 : ∀ j : Fin 41, ((model_relativeHlawka330Band2Box0680.support (supportIndex_relativeHlawka330Band2Box0680 256 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0680 : ∀ j, ((model_relativeHlawka330Band2Box0680.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0680 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0680_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0680 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0680_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0680 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0680_through192 a
    rwa [hEq] at hValid
  by_cases ht256 : j.val<256
  · let a : Fin 64 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0680 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0680_through256 a
    rwa [hEq] at hValid
  by_cases ht297 : j.val<297
  · let a : Fin 41 := ⟨j.val-256,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0680 256 (by decide) a=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0680_through297 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0680_0_valid : leaf_relativeHlawka330Band2Box0680_0.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_1_valid : leaf_relativeHlawka330Band2Box0680_1.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_2_valid : leaf_relativeHlawka330Band2Box0680_2.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_3_valid : leaf_relativeHlawka330Band2Box0680_3.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_4_valid : leaf_relativeHlawka330Band2Box0680_4.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_5_valid : leaf_relativeHlawka330Band2Box0680_5.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_6_valid : leaf_relativeHlawka330Band2Box0680_6.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_7_valid : leaf_relativeHlawka330Band2Box0680_7.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_8_valid : leaf_relativeHlawka330Band2Box0680_8.Valid model_relativeHlawka330Band2Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_9_valid : leaf_relativeHlawka330Band2Box0680_9.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_10_valid : leaf_relativeHlawka330Band2Box0680_10.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_11_valid : leaf_relativeHlawka330Band2Box0680_11.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_12_valid : leaf_relativeHlawka330Band2Box0680_12.Valid model_relativeHlawka330Band2Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_13_valid : leaf_relativeHlawka330Band2Box0680_13.Valid model_relativeHlawka330Band2Box0680 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0680_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_14_valid : leaf_relativeHlawka330Band2Box0680_14.Valid model_relativeHlawka330Band2Box0680 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_15_valid : leaf_relativeHlawka330Band2Box0680_15.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0680_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_16_valid : leaf_relativeHlawka330Band2Box0680_16.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_17_valid : leaf_relativeHlawka330Band2Box0680_17.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_18_valid : leaf_relativeHlawka330Band2Box0680_18.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_19_valid : leaf_relativeHlawka330Band2Box0680_19.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_20_valid : leaf_relativeHlawka330Band2Box0680_20.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_21_valid : leaf_relativeHlawka330Band2Box0680_21.Valid model_relativeHlawka330Band2Box0680 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_22_valid : leaf_relativeHlawka330Band2Box0680_22.Valid model_relativeHlawka330Band2Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_23_valid : leaf_relativeHlawka330Band2Box0680_23.Valid model_relativeHlawka330Band2Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_23 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_24_valid : leaf_relativeHlawka330Band2Box0680_24.Valid model_relativeHlawka330Band2Box0680 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0680_24 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_25_valid : leaf_relativeHlawka330Band2Box0680_25.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_25 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_26_valid : leaf_relativeHlawka330Band2Box0680_26.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_26 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_27_valid : leaf_relativeHlawka330Band2Box0680_27.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_27 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_28_valid : leaf_relativeHlawka330Band2Box0680_28.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0680_28 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_29_valid : leaf_relativeHlawka330Band2Box0680_29.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_29 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_30_valid : leaf_relativeHlawka330Band2Box0680_30.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_30 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_31_valid : leaf_relativeHlawka330Band2Box0680_31.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_31 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_32_valid : leaf_relativeHlawka330Band2Box0680_32.Valid model_relativeHlawka330Band2Box0680 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_32 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_33_valid : leaf_relativeHlawka330Band2Box0680_33.Valid model_relativeHlawka330Band2Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_33 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_34_valid : leaf_relativeHlawka330Band2Box0680_34.Valid model_relativeHlawka330Band2Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_34 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_35_valid : leaf_relativeHlawka330Band2Box0680_35.Valid model_relativeHlawka330Band2Box0680 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_35 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_36_valid : leaf_relativeHlawka330Band2Box0680_36.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_36 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_37_valid : leaf_relativeHlawka330Band2Box0680_37.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_37 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_38_valid : leaf_relativeHlawka330Band2Box0680_38.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_38 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_39_valid : leaf_relativeHlawka330Band2Box0680_39.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_39 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_40_valid : leaf_relativeHlawka330Band2Box0680_40.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_40 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_41_valid : leaf_relativeHlawka330Band2Box0680_41.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0680_41 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_42_valid : leaf_relativeHlawka330Band2Box0680_42.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0680_42 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_43_valid : leaf_relativeHlawka330Band2Box0680_43.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_43 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_44_valid : leaf_relativeHlawka330Band2Box0680_44.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0680_44 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_45_valid : leaf_relativeHlawka330Band2Box0680_45.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0680_45 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_46_valid : leaf_relativeHlawka330Band2Box0680_46.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_46 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_47_valid : leaf_relativeHlawka330Band2Box0680_47.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_47 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_48_valid : leaf_relativeHlawka330Band2Box0680_48.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_48 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_49_valid : leaf_relativeHlawka330Band2Box0680_49.Valid model_relativeHlawka330Band2Box0680 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_49 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_50_valid : leaf_relativeHlawka330Band2Box0680_50.Valid model_relativeHlawka330Band2Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0680_50 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_51_valid : leaf_relativeHlawka330Band2Box0680_51.Valid model_relativeHlawka330Band2Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_51 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_52_valid : leaf_relativeHlawka330Band2Box0680_52.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0680_52 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_53_valid : leaf_relativeHlawka330Band2Box0680_53.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_53 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_54_valid : leaf_relativeHlawka330Band2Box0680_54.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_54 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_55_valid : leaf_relativeHlawka330Band2Box0680_55.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_55 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_56_valid : leaf_relativeHlawka330Band2Box0680_56.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_56 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_57_valid : leaf_relativeHlawka330Band2Box0680_57.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_57 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_58_valid : leaf_relativeHlawka330Band2Box0680_58.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0680_58 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_59_valid : leaf_relativeHlawka330Band2Box0680_59.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0680_59 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_60_valid : leaf_relativeHlawka330Band2Box0680_60.Valid model_relativeHlawka330Band2Box0680 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_60 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_61_valid : leaf_relativeHlawka330Band2Box0680_61.Valid model_relativeHlawka330Band2Box0680 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_61 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_62_valid : leaf_relativeHlawka330Band2Box0680_62.Valid model_relativeHlawka330Band2Box0680 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_62 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_63_valid : leaf_relativeHlawka330Band2Box0680_63.Valid model_relativeHlawka330Band2Box0680 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_63 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_64_valid : leaf_relativeHlawka330Band2Box0680_64.Valid model_relativeHlawka330Band2Box0680 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0680_64 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_65_valid : leaf_relativeHlawka330Band2Box0680_65.Valid model_relativeHlawka330Band2Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0680_65 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_66_valid : leaf_relativeHlawka330Band2Box0680_66.Valid model_relativeHlawka330Band2Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0680_66 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_67_valid : leaf_relativeHlawka330Band2Box0680_67.Valid model_relativeHlawka330Band2Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_67 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_68_valid : leaf_relativeHlawka330Band2Box0680_68.Valid model_relativeHlawka330Band2Box0680 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0680_68 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_69_valid : leaf_relativeHlawka330Band2Box0680_69.Valid model_relativeHlawka330Band2Box0680 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0680_69 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_70_valid : leaf_relativeHlawka330Band2Box0680_70.Valid model_relativeHlawka330Band2Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_70 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_71_valid : leaf_relativeHlawka330Band2Box0680_71.Valid model_relativeHlawka330Band2Box0680 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0680_71 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_72_valid : leaf_relativeHlawka330Band2Box0680_72.Valid model_relativeHlawka330Band2Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0680_72 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_73_valid : leaf_relativeHlawka330Band2Box0680_73.Valid model_relativeHlawka330Band2Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0680_73 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0680_74_valid : leaf_relativeHlawka330Band2Box0680_74.Valid model_relativeHlawka330Band2Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0680_74 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0680 : tree_relativeHlawka330Band2Box0680.Valid model_relativeHlawka330Band2Box0680 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_0_valid,leaf_relativeHlawka330Band2Box0680_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0680_2_valid,leaf_relativeHlawka330Band2Box0680_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0680_4_valid,leaf_relativeHlawka330Band2Box0680_5_valid⟩,⟨leaf_relativeHlawka330Band2Box0680_6_valid,leaf_relativeHlawka330Band2Box0680_7_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_8_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_9_valid,leaf_relativeHlawka330Band2Box0680_10_valid⟩,⟨leaf_relativeHlawka330Band2Box0680_11_valid,leaf_relativeHlawka330Band2Box0680_12_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_13_valid,⟨leaf_relativeHlawka330Band2Box0680_14_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0680_15_valid,leaf_relativeHlawka330Band2Box0680_16_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0680_17_valid,leaf_relativeHlawka330Band2Box0680_18_valid⟩,leaf_relativeHlawka330Band2Box0680_19_valid⟩,leaf_relativeHlawka330Band2Box0680_20_valid⟩⟩,leaf_relativeHlawka330Band2Box0680_21_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_22_valid⟩,leaf_relativeHlawka330Band2Box0680_23_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_24_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0680_25_valid,leaf_relativeHlawka330Band2Box0680_26_valid⟩,leaf_relativeHlawka330Band2Box0680_27_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0680_28_valid,leaf_relativeHlawka330Band2Box0680_29_valid⟩,leaf_relativeHlawka330Band2Box0680_30_valid⟩,leaf_relativeHlawka330Band2Box0680_31_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_32_valid⟩,leaf_relativeHlawka330Band2Box0680_33_valid⟩,leaf_relativeHlawka330Band2Box0680_34_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_35_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_36_valid,leaf_relativeHlawka330Band2Box0680_37_valid⟩,leaf_relativeHlawka330Band2Box0680_38_valid⟩,leaf_relativeHlawka330Band2Box0680_39_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_40_valid,⟨leaf_relativeHlawka330Band2Box0680_41_valid,⟨leaf_relativeHlawka330Band2Box0680_42_valid,leaf_relativeHlawka330Band2Box0680_43_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_44_valid⟩,leaf_relativeHlawka330Band2Box0680_45_valid⟩,leaf_relativeHlawka330Band2Box0680_46_valid⟩,leaf_relativeHlawka330Band2Box0680_47_valid⟩,leaf_relativeHlawka330Band2Box0680_48_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_49_valid⟩,leaf_relativeHlawka330Band2Box0680_50_valid⟩,leaf_relativeHlawka330Band2Box0680_51_valid⟩,⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_52_valid,leaf_relativeHlawka330Band2Box0680_53_valid⟩,leaf_relativeHlawka330Band2Box0680_54_valid⟩,leaf_relativeHlawka330Band2Box0680_55_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0680_56_valid,leaf_relativeHlawka330Band2Box0680_57_valid⟩,leaf_relativeHlawka330Band2Box0680_58_valid⟩,leaf_relativeHlawka330Band2Box0680_59_valid⟩,leaf_relativeHlawka330Band2Box0680_60_valid⟩,leaf_relativeHlawka330Band2Box0680_61_valid⟩,leaf_relativeHlawka330Band2Box0680_62_valid⟩⟩,leaf_relativeHlawka330Band2Box0680_63_valid⟩,leaf_relativeHlawka330Band2Box0680_64_valid⟩,leaf_relativeHlawka330Band2Box0680_65_valid⟩,leaf_relativeHlawka330Band2Box0680_66_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0680_67_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0680_68_valid,leaf_relativeHlawka330Band2Box0680_69_valid⟩,leaf_relativeHlawka330Band2Box0680_70_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0680_71_valid,⟨leaf_relativeHlawka330Band2Box0680_72_valid,leaf_relativeHlawka330Band2Box0680_73_valid⟩⟩,leaf_relativeHlawka330Band2Box0680_74_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0680 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0680.orders model_relativeHlawka330Band2Box0680.signs := by
    simpa only [model_relativeHlawka330Band2Box0680,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0680.orders model_relativeHlawka330Band2Box0680.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0680.orders model_relativeHlawka330Band2Box0680.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0680.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0680_0_valid
    · exact cap_relativeHlawka330Band2Box0680_1_valid
    · exact cap_relativeHlawka330Band2Box0680_2_valid
    · exact cap_relativeHlawka330Band2Box0680_3_valid
    · exact cap_relativeHlawka330Band2Box0680_4_valid
    · exact cap_relativeHlawka330Band2Box0680_5_valid
    · exact cap_relativeHlawka330Band2Box0680_6_valid
    · exact cap_relativeHlawka330Band2Box0680_7_valid
    · exact cap_relativeHlawka330Band2Box0680_8_valid
    · exact cap_relativeHlawka330Band2Box0680_9_valid
    · exact cap_relativeHlawka330Band2Box0680_10_valid
    · exact cap_relativeHlawka330Band2Box0680_11_valid
    · exact cap_relativeHlawka330Band2Box0680_12_valid
    · exact cap_relativeHlawka330Band2Box0680_13_valid
    · exact cap_relativeHlawka330Band2Box0680_14_valid
    · exact cap_relativeHlawka330Band2Box0680_15_valid
    · exact cap_relativeHlawka330Band2Box0680_16_valid
    · exact cap_relativeHlawka330Band2Box0680_17_valid
    · exact cap_relativeHlawka330Band2Box0680_18_valid
    · exact cap_relativeHlawka330Band2Box0680_19_valid
    · exact cap_relativeHlawka330Band2Box0680_20_valid
    · exact cap_relativeHlawka330Band2Box0680_21_valid
    · exact cap_relativeHlawka330Band2Box0680_22_valid
    · exact cap_relativeHlawka330Band2Box0680_23_valid
    · exact cap_relativeHlawka330Band2Box0680_24_valid
    · exact cap_relativeHlawka330Band2Box0680_25_valid
    · exact cap_relativeHlawka330Band2Box0680_26_valid
    · exact cap_relativeHlawka330Band2Box0680_27_valid
    · exact cap_relativeHlawka330Band2Box0680_28_valid
    · exact cap_relativeHlawka330Band2Box0680_29_valid
    · exact cap_relativeHlawka330Band2Box0680_30_valid
    · exact cap_relativeHlawka330Band2Box0680_31_valid
    · exact cap_relativeHlawka330Band2Box0680_32_valid
    · exact cap_relativeHlawka330Band2Box0680_33_valid
    · exact cap_relativeHlawka330Band2Box0680_34_valid
    · exact cap_relativeHlawka330Band2Box0680_35_valid
    · exact cap_relativeHlawka330Band2Box0680_36_valid
    · exact cap_relativeHlawka330Band2Box0680_37_valid
    · exact cap_relativeHlawka330Band2Box0680_38_valid
    · exact cap_relativeHlawka330Band2Box0680_39_valid
  have hExtra : model_relativeHlawka330Band2Box0680.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0680.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0680,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0680.signs i (model_relativeHlawka330Band2Box0680.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0680 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0680,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0680 valid_relativeHlawka330Band2Box0680
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0680 p ha hb X h he ht

#print axioms solution
