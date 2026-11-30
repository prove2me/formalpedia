-- Prove2me | solution 1 for Hlawka330.b2r67
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:15:27.563239+00:00
-- url     : https://prove2.me/submissions/7bc5ff11-a35b-42b0-903b-539d52f332c2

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
private def cap_relativeHlawka330Band2Box0670_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_0_valid : cap_relativeHlawka330Band2Box0670_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_1_valid : cap_relativeHlawka330Band2Box0670_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_2_valid : cap_relativeHlawka330Band2Box0670_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_2) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_3_valid : cap_relativeHlawka330Band2Box0670_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_4_valid : cap_relativeHlawka330Band2Box0670_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_5_valid : cap_relativeHlawka330Band2Box0670_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_6_valid : cap_relativeHlawka330Band2Box0670_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_6) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_7_valid : cap_relativeHlawka330Band2Box0670_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_7) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0670_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0670_8_valid : cap_relativeHlawka330Band2Box0670_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0670_8) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0670 : ChartReplay 128 82 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 42240584357178447775814902129876023717488369683590624718172531758781529649379186673484258306915901847692344547886162357299174795227019660548998462538906115777563739814014496537958037778883584505119946710187621283104414584729151160647817339304709592900814073008872022035272992310591690179021165199459882956422668938140265772784955642208815740934551984649393310317538695984053541474388799425022141947973540478401134579267638389271441780691011397821571657117552633285911365538171825432711804127464034189369104682621838160262731381449864383939570950529184391205704966746863404716992242587960706655873817748438102969151148196580724897342133638638300325238639801339091473202282734803458854608990454756702093455195356695347301680427739928562662245789260727654973455287428868989051656406885462967126447816518740036984451580064411421641568017838301554302809905954569193591795704316502542599347379147055802343845615030296878386387184188379682253127792803299342017461843453357634975494967730179753999251034158330842301137215735469743160531520943319172927026279026894721255604664648497247181656202505771453344550842790148023644481142950241094776395376839842728600245325065816520687214592199235824331109360714060036963155375676191422768059278096459483564307836128293321558431600979674299476202084142175214154397005301488954760278333001370361411542192321552975155797388075107815352546951607650732636871429449479698974597109954153113142591973207319372809618687595147517938868183055031903654542928170647766851188010290764871795844642878056703432070915116413821387226148912544662302297923782043081781974881989187734089733152385510853238430596198824552245842033546727073828799857422102269004296553117485723152539393335384055822103076467046529760949796862026314086582930216747966670718029401759475586452420398646124778231940254983250976957915321974563731645820190700497072466746686198507793412473022734200899968794093105437596741803990976016485037497613532561388889046848709223065663899261140168537915627530901197908016226755033616366083936076394216926569678005603449381731222766756960381269656704163958317881463925806126457645253313226864024 j.val
  caps := ![cap_relativeHlawka330Band2Box0670_0,cap_relativeHlawka330Band2Box0670_1,cap_relativeHlawka330Band2Box0670_2,cap_relativeHlawka330Band2Box0670_3,cap_relativeHlawka330Band2Box0670_4,cap_relativeHlawka330Band2Box0670_5,cap_relativeHlawka330Band2Box0670_6,cap_relativeHlawka330Band2Box0670_7,cap_relativeHlawka330Band2Box0670_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0670_0 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903232583806121758371296104304251255339586291618172400057226278364502936816785415739884529141494753568989663360565866755723462789741301882356698702680309558252421467480886714099843534187025452445795410310653863382352256354824935179181917720785025 (-52542503695257413285433/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_1 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903168326026411468794861982579697512629903241913015107360184725687196445579345514545018943801314736308587837041226575092205614901778157267951654606761016378125100705663327337586742841318672243278999123526831339544391923010525301009246228667129985 (-52541637658237313041683/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_2 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903044160304530906049326815072697166333608769559741183923898795871277283975024039248554914578006249996693625880189432640398506051261817715306615916845603094982650651087257622175704968649926131273947410169922882576494740818080374438825774497812609 (-210159865833953522119617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_3 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903160980791762578307514783989267461664007040394202793930835712758273867273551398671544860096169703706311581911609551140406653882319044763975774286361490786321725500186605989440306801689773489774720327801694814626614485052221928242586502679429249 (-105083078217806198351229/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_4 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3902993863680038627968715887247218618299205964267766052141947095175631496165420847738182540948002193923404735697830173719342138969933866872496817342634264185304521454762650107202761147502837410906761256305154029983339728207739990564110286395379841 (-13134822562580988584787/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_5 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903266002019080580916484596989462847985939624481012570566464661314031851335945033548110533453266747725533215663393164842738472710103471479871665015831606467336471482584903878275657612496631286507758197178967777919767689374583959029978746719764611 (-210171810593608192740483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_6 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3901607828320597877103988525271758232514606995206963521833401531764620434838690443191971539209816379095426052326051483929355394048502650370144734934050282109864075817856794089789920432569072921078404399112992688811997195851195980241097896174133379 (-210082525572757136569617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_7 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903484561820277458640808958630782282529464317385421720691051757862224952444629375917802531111683338940519003820311740187953309765458642851316413621313408372308634049687001917300454369738643028444235101320561586394495860984122501206943621086421254 (-8407343274817133139/1870000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_8 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903572366025953457724742283269564732816682524245389394974735816500639119747631794071514600029289388859848466583843984091975222794378722607389977610829791766592687380172121211210286943273810552448515697897607836078740659087906284670206675481239814 (-52547077193537980876467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_9 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3903294601549734488503065339648535323236465014401680691834981499265096342219070854801472239060097338608766383985518863267342909283093204499144090065367758659351582012338718853574751237682685319956268220403891731550639844650281494849620792514183299 (-105086677175973394347933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_10 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3902673616658740806562879418750355733066047502689103607853028075337599096763744874545096438188354503131579523927983552389157243407648428557565136100944822991759276833882233507231106716204117131610373785437793769856995790916577950860649454416404742 (-8405596578040720364979/1870000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_11 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3902734306008852805924517135457383052467878755264534966515346833284847926456232465114209607837039589561893645341077045592531162182631987802015782154485926664485910623940525365863720354689845111773252672056760094888441096690129194517866892559360262 (-210143186329905844134477/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0670_12 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3901297713555606709454205577561669522156080578056946446700045424712657653174427756048937850711379960392937960099623280309358840415237300035576280268168370608477299641292523482674641321756520783499622183818530953821118298203253565453317071200297223 (-1312911447702771549381/292187500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0670 : ChartTree 82 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0670_0)
            (.leaf leaf_relativeHlawka330Band2Box0670_1))
          (.leaf leaf_relativeHlawka330Band2Box0670_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0670_3)
          (.leaf leaf_relativeHlawka330Band2Box0670_4)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0670_5)
            (.leaf leaf_relativeHlawka330Band2Box0670_6))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0670_7)
            (.leaf leaf_relativeHlawka330Band2Box0670_8)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0670_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0670_10)
            (.leaf leaf_relativeHlawka330Band2Box0670_11)))))
    (.leaf leaf_relativeHlawka330Band2Box0670_12)

private def supportIndex_relativeHlawka330Band2Box0670 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0670_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0670.support (supportIndex_relativeHlawka330Band2Box0670 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0670_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band2Box0670.support (supportIndex_relativeHlawka330Band2Box0670 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0670 : ∀ j, ((model_relativeHlawka330Band2Box0670.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0670 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0670_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0670 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0670_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0670_0_valid : leaf_relativeHlawka330Band2Box0670_0.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0670_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_1_valid : leaf_relativeHlawka330Band2Box0670_1.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0670_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_2_valid : leaf_relativeHlawka330Band2Box0670_2.Valid model_relativeHlawka330Band2Box0670 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0670_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_3_valid : leaf_relativeHlawka330Band2Box0670_3.Valid model_relativeHlawka330Band2Box0670 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0670_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_4_valid : leaf_relativeHlawka330Band2Box0670_4.Valid model_relativeHlawka330Band2Box0670 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0670_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_5_valid : leaf_relativeHlawka330Band2Box0670_5.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0670_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_6_valid : leaf_relativeHlawka330Band2Box0670_6.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0670_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_7_valid : leaf_relativeHlawka330Band2Box0670_7.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0670_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_8_valid : leaf_relativeHlawka330Band2Box0670_8.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0670_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_9_valid : leaf_relativeHlawka330Band2Box0670_9.Valid model_relativeHlawka330Band2Box0670 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0670_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_10_valid : leaf_relativeHlawka330Band2Box0670_10.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0670_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_11_valid : leaf_relativeHlawka330Band2Box0670_11.Valid model_relativeHlawka330Band2Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0670_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0670_12_valid : leaf_relativeHlawka330Band2Box0670_12.Valid model_relativeHlawka330Band2Box0670 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0670) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0670_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0670 : tree_relativeHlawka330Band2Box0670.Valid model_relativeHlawka330Band2Box0670 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0670_0_valid,leaf_relativeHlawka330Band2Box0670_1_valid⟩,leaf_relativeHlawka330Band2Box0670_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0670_3_valid,leaf_relativeHlawka330Band2Box0670_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0670_5_valid,leaf_relativeHlawka330Band2Box0670_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0670_7_valid,leaf_relativeHlawka330Band2Box0670_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0670_9_valid,⟨leaf_relativeHlawka330Band2Box0670_10_valid,leaf_relativeHlawka330Band2Box0670_11_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0670_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0670 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0670.orders model_relativeHlawka330Band2Box0670.signs := by
    simpa only [model_relativeHlawka330Band2Box0670,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0670.orders model_relativeHlawka330Band2Box0670.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0670.orders model_relativeHlawka330Band2Box0670.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0670.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0670_0_valid
    · exact cap_relativeHlawka330Band2Box0670_1_valid
    · exact cap_relativeHlawka330Band2Box0670_2_valid
    · exact cap_relativeHlawka330Band2Box0670_3_valid
    · exact cap_relativeHlawka330Band2Box0670_4_valid
    · exact cap_relativeHlawka330Band2Box0670_5_valid
    · exact cap_relativeHlawka330Band2Box0670_6_valid
    · exact cap_relativeHlawka330Band2Box0670_7_valid
    · exact cap_relativeHlawka330Band2Box0670_8_valid
  have hExtra : model_relativeHlawka330Band2Box0670.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0670.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0670,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0670.signs i (model_relativeHlawka330Band2Box0670.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0670 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0670,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0670 valid_relativeHlawka330Band2Box0670
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0670 p ha hb X h he ht

#print axioms solution
