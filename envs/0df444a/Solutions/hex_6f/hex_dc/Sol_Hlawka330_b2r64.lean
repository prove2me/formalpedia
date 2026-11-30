-- Prove2me | solution 1 for Hlawka330.b2r64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:33:04.551745+00:00
-- url     : https://prove2.me/submissions/19a4b4d5-3ff9-4c3d-a15c-161c28c0b6af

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
private def cap_relativeHlawka330Band2Box0640_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_0_valid : cap_relativeHlawka330Band2Box0640_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_1_valid : cap_relativeHlawka330Band2Box0640_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_2_valid : cap_relativeHlawka330Band2Box0640_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_2) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_3_valid : cap_relativeHlawka330Band2Box0640_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_4_valid : cap_relativeHlawka330Band2Box0640_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_5_valid : cap_relativeHlawka330Band2Box0640_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_6_valid : cap_relativeHlawka330Band2Box0640_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_6) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_7_valid : cap_relativeHlawka330Band2Box0640_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_7) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0640_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0640_8_valid : cap_relativeHlawka330Band2Box0640_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0640_8) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0640 : ChartReplay 128 92 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 322181671377024749472059874957832518552122139883361961518960579843729237462488161912431018521597696692765524033798672077790391447104645351753889510754912681964286769250029499894282981134815238563679350599171811472236517224436637937315337914977838204951565374537372675386525949205412636355691859933831538310477759746031972354126980059785741868506480286821153055188534744607566815402592254646562712797541811447055858621899800888369213106620437841038454691213503170281101854194370731179225968860271908993765531087422466380860657056176841874522869897526531146988404096287521320060628723228978669945094075235062422404998573889363870942814325210389067561068408448053015977028639535654588114228658588184308012190137749281981655868999416382619384108420884316003280997503821947538822788281731724854003322485028889810952404818053157422154650106703146966969176796887877641200946496293282564995832671477139024440878979143949198689374499985122768904834467946388658251337073770616416805790775594843095264296836752389496428487324546916236075976816910426669484847351422484943261662144099257369553713569265651870264689076443727670549824887308248421354765900892614015806298144318602161543067125462874709637962879035967901957491519686011054128736387542525295486823994043176696045914933631903518338876849334267880263409287085824650052258088161997017104840451536400451608733825586538116350226474305243700667585409706453443101614226527700379173947160798774727768008264912905195935952007637114995885019579934012325973665140606059917564407440528098587676966930075470755943642708063413178555296462564917277885866215168564399840496583408751069418168580729761975288468140261038405897153973871089835064616454569549315195889168186453503433408832857176253120429044848383527231432342359267650027620602783203159654609193519332111311893362268249336765264899137929150933742761195755892359690487851005396987038892441817409044048350764037098317038762491896865357479372607694911771026945474078600954703848537767303600813950074349963178017106039048902649213483459322744871154800782121368173604009635115367175644451804997568336013314955738182628655128239872407666098827408664178982575653754857814952080065111821453815257009368881788373951035344526060138217692144825501336910722385160119685036550300460512822788524453615769286261944085513574702876080514502493949648177528162600243639048995550083109271741780495095068522292 j.val
  caps := ![cap_relativeHlawka330Band2Box0640_0,cap_relativeHlawka330Band2Box0640_1,cap_relativeHlawka330Band2Box0640_2,cap_relativeHlawka330Band2Box0640_3,cap_relativeHlawka330Band2Box0640_4,cap_relativeHlawka330Band2Box0640_5,cap_relativeHlawka330Band2Box0640_6,cap_relativeHlawka330Band2Box0640_7,cap_relativeHlawka330Band2Box0640_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0640_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903246440773615162518652638694362154385366285482311764605104747525738435440031515403814270665282139849705805535506839015884375915055400472127813137637839982172519828741818927343135031482808666845262893827864488382254212479325916657046245477494913 (-105085381180560473956299/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903159678445193633771932377689091619338309192324569146500205016365396751882447999216810624703172952989737850878253032993147525822013343260492594423847478850612715056231885502319286545585708723538946109086875183775795073816113598365978532179947649 (-105083042496999734547933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903044004022942473492176302018583528421162710167377508868822449226878357810418385514052666123729961426245136659248499142910197278643621237939648582085273192584530186970199506582477813927862485266066504350893492268092883584538813013176080389972097 (-210159857425533935715483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903154286730398342017808138374623377611404106999681558176446857487389267008624348743483318137799963866675491056941246653971807231989956843555862837053044384220424768966097388260540425434532970302362768018980036409475891180636397983222770008862849 (-105082897728991635367863/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903037518337028737140492299895076075961640088022445154464921094316399874246536585339019579841350718496193065790096149101977821198442456724743902008824296222976505286358547217218707886320898227872623020679006724077260134269389894677041018401849473 (-210159512176949175980343/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3887920244022023639949619672760023178444864816021188373312500520374172121820140463415415929996443516124311206971470461515988275579521063963310700098121874496251234581313955174750379027922911676842771160609403306317183348109636267674599507699552385 (-6542047437607057947081/1460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903778006549186212870310024748427290839922300145656498076912246438326820960699578503782600651243536198240876550899818968109624073855875821992482780459162098563800450230829750096396785199616674501911506143722646180284123808014051163475715246498050 (-210199383297033890115483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903435072650657643066439298341487437444668734624630914630407762500735269556554324430009997958275766235032950797121437494707424388270273531757886595694371824203838500741300910090186655597870747608494994537591037595163725918617584365940467605938434 (-210180915215358146494617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903690723282136985744662391586421556229977001661504854783546970893595155926013947075935441841686340897455603207093699618559807055433899790600709097584359104979167223309691344594973820339752752434044315458104766971732584675749052758891648718971144 (-210194681355385094377983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903597397127008073097256898768663682698232803147451800442821854000092367329929268786697796363184501965377476713594350199469984933494086041852203168120189560912808444748380479410458151162305250376364935402202393635680229691032926788953910233506056 (-52547413720038299401467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903182964401846208947972093186930493427931676428413591926606766991312180211941180138636537984803780544616199039953221585395690640406412999453564202770927907192368267530052200149115589701627804972778986164166198140015966155233440105185132726952194 (-210167340160558053248751/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3902745480142413546762760741140051469807064276548287572940052803345997639587719405284480632949538475667944061819453518568317644514859229895909417610870377278213036517189632264570106518308958816229591505833179395281480069369726641455800015525392515 (-210143782126537425384477/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3903063487127613045644521189768896642257439967708705344525384925841812819985010588477972113847961535401761647766609876820583952832346208068107637059482947161484782547869279287198461727936981220282783920078403017520585235313574310152575527255777544 (-210160910621181913317843/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_13 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3902926402127768616482699969930884551179105612710438495999219353378305709375610989965749064414281273462033754530973588250527651681423089369580027961145577437572127237623953879319215877670917379379047050424966415038350376772927092007835841766859016 (-210153523936721136759477/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0640_14 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3902934033878662462705697139840185380465173344807848496159251585718184155846128623637699620689227008370072794970377173771477776196467230548989000694065706281983383682468488140642123858732291536789595723681321598304812440090173024448622647003554053 (-210153937809574539705843/46750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0640 : ChartTree 92 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0640_0)
            (.leaf leaf_relativeHlawka330Band2Box0640_1))
          (.leaf leaf_relativeHlawka330Band2Box0640_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0640_3)
          (.leaf leaf_relativeHlawka330Band2Box0640_4)))
      (.leaf leaf_relativeHlawka330Band2Box0640_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0640_6)
            (.leaf leaf_relativeHlawka330Band2Box0640_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0640_8)
            (.leaf leaf_relativeHlawka330Band2Box0640_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0640_10)
            (.leaf leaf_relativeHlawka330Band2Box0640_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0640_12)
            (.leaf leaf_relativeHlawka330Band2Box0640_13))))
      (.leaf leaf_relativeHlawka330Band2Box0640_14))

private def supportIndex_relativeHlawka330Band2Box0640 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0640_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0640.support (supportIndex_relativeHlawka330Band2Box0640 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0640_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band2Box0640.support (supportIndex_relativeHlawka330Band2Box0640 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0640 : ∀ j, ((model_relativeHlawka330Band2Box0640.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0640 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0640_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0640 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0640_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0640_0_valid : leaf_relativeHlawka330Band2Box0640_0.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_1_valid : leaf_relativeHlawka330Band2Box0640_1.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_2_valid : leaf_relativeHlawka330Band2Box0640_2.Valid model_relativeHlawka330Band2Box0640 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0640_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_3_valid : leaf_relativeHlawka330Band2Box0640_3.Valid model_relativeHlawka330Band2Box0640 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_4_valid : leaf_relativeHlawka330Band2Box0640_4.Valid model_relativeHlawka330Band2Box0640 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_5_valid : leaf_relativeHlawka330Band2Box0640_5.Valid model_relativeHlawka330Band2Box0640 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0640_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_6_valid : leaf_relativeHlawka330Band2Box0640_6.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_7_valid : leaf_relativeHlawka330Band2Box0640_7.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_8_valid : leaf_relativeHlawka330Band2Box0640_8.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_9_valid : leaf_relativeHlawka330Band2Box0640_9.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_10_valid : leaf_relativeHlawka330Band2Box0640_10.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_11_valid : leaf_relativeHlawka330Band2Box0640_11.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_12_valid : leaf_relativeHlawka330Band2Box0640_12.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0640_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_13_valid : leaf_relativeHlawka330Band2Box0640_13.Valid model_relativeHlawka330Band2Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0640_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0640_14_valid : leaf_relativeHlawka330Band2Box0640_14.Valid model_relativeHlawka330Band2Box0640 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0640) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0640_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0640 : tree_relativeHlawka330Band2Box0640.Valid model_relativeHlawka330Band2Box0640 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0640_0_valid,leaf_relativeHlawka330Band2Box0640_1_valid⟩,leaf_relativeHlawka330Band2Box0640_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0640_3_valid,leaf_relativeHlawka330Band2Box0640_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0640_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0640_6_valid,leaf_relativeHlawka330Band2Box0640_7_valid⟩,⟨leaf_relativeHlawka330Band2Box0640_8_valid,leaf_relativeHlawka330Band2Box0640_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0640_10_valid,leaf_relativeHlawka330Band2Box0640_11_valid⟩,⟨leaf_relativeHlawka330Band2Box0640_12_valid,leaf_relativeHlawka330Band2Box0640_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0640_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0640 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0640.orders model_relativeHlawka330Band2Box0640.signs := by
    simpa only [model_relativeHlawka330Band2Box0640,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0640.orders model_relativeHlawka330Band2Box0640.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0640.orders model_relativeHlawka330Band2Box0640.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0640.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0640_0_valid
    · exact cap_relativeHlawka330Band2Box0640_1_valid
    · exact cap_relativeHlawka330Band2Box0640_2_valid
    · exact cap_relativeHlawka330Band2Box0640_3_valid
    · exact cap_relativeHlawka330Band2Box0640_4_valid
    · exact cap_relativeHlawka330Band2Box0640_5_valid
    · exact cap_relativeHlawka330Band2Box0640_6_valid
    · exact cap_relativeHlawka330Band2Box0640_7_valid
    · exact cap_relativeHlawka330Band2Box0640_8_valid
  have hExtra : model_relativeHlawka330Band2Box0640.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0640.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0640,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0640.signs i (model_relativeHlawka330Band2Box0640.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0640 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0640,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0640 valid_relativeHlawka330Band2Box0640
private def model_relativeHlawka330Band2Box0641 : ChartReplay 128 44 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 69016427602008856302408288981382898219318884737661640787710491346199546320041485174413878872847862975723196573280427800779107666290879873936862078240585846508061355696594287486632802984808590434588684590430731161119932299114697383438806701219371286041153285957282417697144303010179962790670998468912738133900359074086381351195331893240192997245794441234648201136243063041959472176730612485840695014474954338622836612835518431352772377564971962942989296443307956756294070962675478599010112172085433059115974742884344251426679664505966779892980160327586663004259186542313503012316358235568320842223799452650274243874474681161080127858038084442711224926111943015881550332949921961698722386981379159338255336148059231367900840130489297179451662526222655364960432162235175113775952013691929206979115789388925395596470238837131027577698549786425337843586305253110908199661186842606568535653675149887317776835429731938286021564490889233384511485503070478983762473296759048890153205135230325750459429602566487929760170489679119907502515104205528015676135091615299436433578166372608484439408204158571320650998374208682281912317319663001264238357844 j.val
  caps := ![cap_relativeHlawka330Band2Box0640_6,cap_relativeHlawka330Band2Box0640_4,cap_relativeHlawka330Band2Box0640_0,cap_relativeHlawka330Band2Box0640_7,cap_relativeHlawka330Band2Box0640_2,cap_relativeHlawka330Band2Box0640_8,cap_relativeHlawka330Band2Box0640_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0641_0 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3903421944997243214680793859789526939322160800099868477447721510751008723607623856746239433175423154207699293107606580927555322023842544853469541400130838294549158143760259305917218822471845462686668429975192535327593821755792463762275367929749760 (-105090106600151946422933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_1 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3900797456191552441509936490151363838968720027394121894781776483623886455350978326266977820947954266331362225751406137637730210549656458606448906399511944005173642289036380362911000509410415877231776408214532246603388361105405642580623035064623360 (-210038890864676283926709/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_2 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3900991583971115167755810722067120653129344004068388843107367845855056392193747501617003711986419377692919494805346610540247866806719996948976547480159585363812500240785414209819753755967572689592056938152270745732815161898316077770272116120723714 (-210049346808062323665483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_3 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3902978261568142811453440050493992377832085272876758629721489079021759718972117083855625194612064177853825451798309144340375230150641914264800951949126317760791376138205531120897653243185265030895286125630038792734758015263207872140309840463896834 (-210156317145382959052983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_4 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3902870609600756044942180689819529762423872268462301431345720478824462891424948031093866085329428194274859091734393308888534891909723266580853924046600593411068300963953589547393667543405461333647872754257451760911411825507148406169724050165403776 (-52537630169364337361613/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_5 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3903006235972443745441778971326491117994130888434904509401856672651494131075198873802604343552369062375567655105877290607570138313076915794214889146790649024239403433249898268840753751594939254878012256074498556348554375599045812486766261679137026 (-26269727936560406028949/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0641_6 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 3901555187472281747380880215060708275489308118261713253220700365695441333587216225126335188742590529119389651807543153255005108928320515729168054728444677405952170143293785321974305361517925740381105031946022960266244779173538528785059057179582592 (-105039846606584712766089/23375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0641 : ChartTree 44 7 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0641_0)
      (.leaf leaf_relativeHlawka330Band2Box0641_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0641_2)
          (.leaf leaf_relativeHlawka330Band2Box0641_3))
        (.leaf leaf_relativeHlawka330Band2Box0641_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0641_5)
        (.leaf leaf_relativeHlawka330Band2Box0641_6)))

private theorem support_relativeHlawka330Band2Box0641 : ∀ j, ((model_relativeHlawka330Band2Box0641.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0641_0_valid : leaf_relativeHlawka330Band2Box0641_0.Valid model_relativeHlawka330Band2Box0641 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0641_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_1_valid : leaf_relativeHlawka330Band2Box0641_1.Valid model_relativeHlawka330Band2Box0641 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0641_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_2_valid : leaf_relativeHlawka330Band2Box0641_2.Valid model_relativeHlawka330Band2Box0641 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0641_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_3_valid : leaf_relativeHlawka330Band2Box0641_3.Valid model_relativeHlawka330Band2Box0641 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0641_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_4_valid : leaf_relativeHlawka330Band2Box0641_4.Valid model_relativeHlawka330Band2Box0641 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0641_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_5_valid : leaf_relativeHlawka330Band2Box0641_5.Valid model_relativeHlawka330Band2Box0641 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0641_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0641_6_valid : leaf_relativeHlawka330Band2Box0641_6.Valid model_relativeHlawka330Band2Box0641 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0641) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0641_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0641 : tree_relativeHlawka330Band2Box0641.Valid model_relativeHlawka330Band2Box0641 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0641_0_valid,leaf_relativeHlawka330Band2Box0641_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0641_2_valid,leaf_relativeHlawka330Band2Box0641_3_valid⟩,leaf_relativeHlawka330Band2Box0641_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0641_5_valid,leaf_relativeHlawka330Band2Box0641_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0641 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0641.orders model_relativeHlawka330Band2Box0641.signs := by
    simpa only [model_relativeHlawka330Band2Box0641,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0641.orders model_relativeHlawka330Band2Box0641.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0641.orders model_relativeHlawka330Band2Box0641.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0641.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0640_6_valid
    · exact cap_relativeHlawka330Band2Box0640_4_valid
    · exact cap_relativeHlawka330Band2Box0640_0_valid
    · exact cap_relativeHlawka330Band2Box0640_7_valid
    · exact cap_relativeHlawka330Band2Box0640_2_valid
    · exact cap_relativeHlawka330Band2Box0640_8_valid
    · exact cap_relativeHlawka330Band2Box0640_5_valid
  have hExtra : model_relativeHlawka330Band2Box0641.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0641.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0641,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0641.signs i (model_relativeHlawka330Band2Box0641.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0641 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0641,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0641 valid_relativeHlawka330Band2Box0641
private def model_relativeHlawka330Band2Box0642 : ChartReplay 128 38 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 170437137667125771668704900412931967098069946251354991458208289362238410140432050814299222572088879361313009265158392051348781461145054443962664427850051592900023724460194827519103860282490819130435417711399406026188385450845481916664408705655147130376860110624433504464574070745727217356841800387574330183941540806643245496018963226432956345439454589386676094580671730551802126278961965354672622932139196862062252695448517176376251493447094237894005253875034704077914916795106640115934023090881320137876564549405984030499791407119907741392371653217662878648536279169539141252914123298785099967699965291978752651378912943067438250860893393786921317591644842957063171652305349050734380815182003309536184624008195033516874190062575221501460354810101692616038111648207943689210560277463745851519574267595750851470111002278833765325253479030278281946956824155839954784704064700739172845715962314884543728829436819982946924804507032523999435189546057984560660407372220529140282965046964244 j.val
  caps := ![cap_relativeHlawka330Band2Box0640_0,cap_relativeHlawka330Band2Box0640_6,cap_relativeHlawka330Band2Box0640_2,cap_relativeHlawka330Band2Box0640_8,cap_relativeHlawka330Band2Box0640_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0642_0 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3903322810376416595982809140411497384280807338905560974696528729096022321746499952030601114529753633371875190634998918395751644896147839338719419099659563669483656841210184486577467250577531620559605451728449022067912966577104774976492825760301185 (-210174871520365270165983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_1 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3903285354889094562258075469759386705416953277596061021904388956993333077531080387904167862032757044254915216034326338406064477935880189442867599119465331862053982654446140101149103568860364597906003053505048600449369197332567796214502482268102914 (-105086426257579942797933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_2 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3902798042849935327291725337875979274550531904268736985723101642106539750642546017722521155728906694352772311899695924791951980028464299120225431259028625985813162692671973349613255600135629522835766656011999775208608541141933595372747381592793347 (-52536653918452655135433/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_3 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3900973272978356455275118640513674065887827496607143421201541247743150573882346105150339574743892712215934156445712739728680624495970313399073455697657217937617820434145573252030931681719850561177342069272113407933783064298940937562860510120485124 (-26256044951359978010199/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_4 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3903105839438034265638077442678738635644086155415659671311824013261668533655197626395274175721537621109790106067367687306987883923623862621383315756167876438746652156116348981156190129591317055190623079774640457301904611146891298431071509072552194 (-210163191488653279894617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_5 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3902543981081269967965060038283565829836736101222306512275243972272705957018854085394423379279113406031169547897515574017193082888516598336776293098004394750476399331716686730584689932972918411514515981109656498684355414592536126189857132623929603 (-210132933518556046692843/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0642_6 : ReplayLeaf 38 5 := (decodeReplayLeaf 16 3902506733969399006718067830856590085818268366385643398838522295552165850075518425480753308118890807090932451104339425991223137814381090084158561054915423040022784556470153850666537242006730747595242929075316436137413206773627828242869716455497988 (-105065464617598359217863/23375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0642 : ChartTree 38 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0642_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0642_1)
          (.leaf leaf_relativeHlawka330Band2Box0642_2))
        (.leaf leaf_relativeHlawka330Band2Box0642_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0642_4)
          (.leaf leaf_relativeHlawka330Band2Box0642_5))
        (.leaf leaf_relativeHlawka330Band2Box0642_6)))

private theorem support_relativeHlawka330Band2Box0642 : ∀ j, ((model_relativeHlawka330Band2Box0642.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0642_0_valid : leaf_relativeHlawka330Band2Box0642_0.Valid model_relativeHlawka330Band2Box0642 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0642_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_1_valid : leaf_relativeHlawka330Band2Box0642_1.Valid model_relativeHlawka330Band2Box0642 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0642_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_2_valid : leaf_relativeHlawka330Band2Box0642_2.Valid model_relativeHlawka330Band2Box0642 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0642_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_3_valid : leaf_relativeHlawka330Band2Box0642_3.Valid model_relativeHlawka330Band2Box0642 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0642_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_4_valid : leaf_relativeHlawka330Band2Box0642_4.Valid model_relativeHlawka330Band2Box0642 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0642_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_5_valid : leaf_relativeHlawka330Band2Box0642_5.Valid model_relativeHlawka330Band2Box0642 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0642_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0642_6_valid : leaf_relativeHlawka330Band2Box0642_6.Valid model_relativeHlawka330Band2Box0642 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0642) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0642_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0642 : tree_relativeHlawka330Band2Box0642.Valid model_relativeHlawka330Band2Box0642 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0642_0_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0642_1_valid,leaf_relativeHlawka330Band2Box0642_2_valid⟩,leaf_relativeHlawka330Band2Box0642_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0642_4_valid,leaf_relativeHlawka330Band2Box0642_5_valid⟩,leaf_relativeHlawka330Band2Box0642_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0642 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0642.orders model_relativeHlawka330Band2Box0642.signs := by
    simpa only [model_relativeHlawka330Band2Box0642,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0642.orders model_relativeHlawka330Band2Box0642.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0642.orders model_relativeHlawka330Band2Box0642.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0642.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0640_0_valid
    · exact cap_relativeHlawka330Band2Box0640_6_valid
    · exact cap_relativeHlawka330Band2Box0640_2_valid
    · exact cap_relativeHlawka330Band2Box0640_8_valid
    · exact cap_relativeHlawka330Band2Box0640_5_valid
  have hExtra : model_relativeHlawka330Band2Box0642.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0642.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0642,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0642.signs i (model_relativeHlawka330Band2Box0642.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0642 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0642,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0642 valid_relativeHlawka330Band2Box0642
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0640 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0641 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0642 p ha hb X h he ht

#print axioms solution
