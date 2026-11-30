-- Prove2me | solution 1 for Hlawka330.b2r65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:33:12.596084+00:00
-- url     : https://prove2.me/submissions/42148ad6-108a-443c-b59a-d37659f4e915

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
private def cap_relativeHlawka330Band2Box0650_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_0_valid : cap_relativeHlawka330Band2Box0650_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_1_valid : cap_relativeHlawka330Band2Box0650_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_2_valid : cap_relativeHlawka330Band2Box0650_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_2) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_3_valid : cap_relativeHlawka330Band2Box0650_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_4_valid : cap_relativeHlawka330Band2Box0650_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_5_valid : cap_relativeHlawka330Band2Box0650_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_5) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_6_valid : cap_relativeHlawka330Band2Box0650_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_6) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0650_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0650_7_valid : cap_relativeHlawka330Band2Box0650_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0650_7) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0650 : ChartReplay 128 88 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 8641763857750234490554842356139056815741399740935819727786364633418936067121421949073308379597313360705062290551229579048269975013879814679185795831420518538774983786549556865322046715948738603734888891852076498167403442416593246413386528276678348501950986492449250779692366168133798152816040539171985313110673308220449269191604596515822901056992428613635475668493687509248417559177085790905145669770187208849793962150384579066191732480665454141770210843854466091560592691370675121937128924314337867867350995045288517194119535018259134121107078407612479170798086254177860517243315518602374430677640197217415388834355785654704090138363667567077465963389054290865219962640034082160049074240162387088720051141747501952806896298855059601213561403001808803620751846991338127776258738000446150896022176655150934652270882520983731917385457102583615980956030984682591109448035470450627423892663040851732603518028807323330941109654335788699443939323354488981730286681212620475186487538273726784156852147566741949636445850327332675733698487203863192157393612056400532505294594123865871014392926221102601606422530139784963556218737912967494763718005846828787239720704091935999002716480310463035452483410922678400000290783521592186570650243829559267540202462140314186262492576381914972305630339422513433340040707225157241718204130879137063226310647389822729201444121651422275678550687821578027819242735152469144934745405596115083568226849297293544526330568796721127673084125536044687072808913206902023918775648439814344886096301273481335100924180590642761117856651175762137878089329944024926812057544714215036973592646249934658488125026920313266064672483794499153428830287080858051946377409626916286973957406303709870857593586046180077144914456942544541838943529875481740093590561857261939389567812057849250777749426446682600095114541995588860046136474338041053167959804844834496591554391193819425619030883989173714659950919690340030713896199830457746208553890342364700461734689244890164655734765174248799432642153500447505190154159253802378119665380097846528811205044422468958984634828179046864401271633856676441416739398473572594790639464640853782879094291373183238032254556827645939201492100335646219920104563180330395798283225247565671385715283482256679594858304438372950472096198679656 j.val
  caps := ![cap_relativeHlawka330Band2Box0650_0,cap_relativeHlawka330Band2Box0650_1,cap_relativeHlawka330Band2Box0650_2,cap_relativeHlawka330Band2Box0650_3,cap_relativeHlawka330Band2Box0650_4,cap_relativeHlawka330Band2Box0650_5,cap_relativeHlawka330Band2Box0650_6,cap_relativeHlawka330Band2Box0650_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0650_0 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3903439709004443273570721807081023681754810491445577704198217024595938305883703165194853740439683158997788338093903385086470218916429212698168129648106620653454515191115467839588786713817480922672716521541992634615529257073609272710277101121937664 (-52545291038011303622933/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_1 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3903072264943487523611631349136383678933853684148148208109443736038109615236750960528547978480193760467555667027709144401312381727375285500909551568942914434277254414391070121797914832539281691014032659587377174165224845699209867759845900562178306 (-210161386274337842040483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_2 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902185861821747818111637579576067511880580586789356331884989789756326605626513812482194659938507828217432703120375011907606777005968368809508915885386361545524173779451247198586322140723903407195981144121088048006661245452808604963250405899739393 (-210113653471981705065483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_3 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902506186983839914491888130551404649533686730534998871745346674320814427014655550462414978051031253156124669121234685019293159330208278930080376855169380787293553143070922172090707741487460284851584244504729358048803869198080400698604241582268672 (-52532724328613199016683/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_4 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902041613915774868361836604827961877359875217520160688138275101260694802527853699282807976761137008640342411745289165031328869004421854386765849234537929517181821125662435890452615260107007190730392772905146755978523598813950525389360600031858816 (-210105884929233300873751/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_5 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3888239865916968704427117963400371077680072881831123881237234553771976354379571945649386069149337626732688699214613375740482618055429912609490038439637953774489450463785310004268677264153160217999714372025866289219991922982539309606250184738214018 (-209362727074350997751709/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_6 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3903114070268349765733143265310950390467789367681188554400934480764718344225055165528509516644445217169063412185609547297013820151403331168405782828982234207295803656054121806569245308160106235808418842362766515033534507011062255302211382080413953 (-210163633542709788990483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_7 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3900469160668457894144158134647062040653340187093537304897863117530154968053346884053722792400254544603370734877905251812900489886407499753413842732247582937551814403268963988534189471811508917098311275248517347888236241419095074278211640075198721 (-210021220015200326519617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_8 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902622356297787648940734562799008722675016078172569493833669549130219374876492074540480662976463309126717118355795378691144375832163536852776015462113201941966637434690582485371419798190783628720387769295985142401348877916790013680456233324617984 (-210137159233183846082117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_9 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902413798518241195163857152840449318962353388618052466565827967054695978999263332665793638311674206131251374114230699713606533122806385068921819632100629548207445464797701785022800610475063865363107027278441712522504050870544355092322505962529026 (-52531481318794664082717/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_10 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902861441080911111553779678367764924699843115628129208991078182660013564869417708471278190581900328925369028251727280451064586218525127514860441075869190512121465542972150757100340129366766253461503341830880039512143709048145936223517526499762433 (-210150027612626628544617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_11 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902195238717044029858448898567931037560813487249281713502882384085944352467576764328334477168044821741189274213543696994626467155219775558247481869514889080664713237746048285707473992521801986127003057697240414077021433585903311164459588970324225 (-26264269512402400185199/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_12 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3903076562687165474016932647705492744157854847885834451812937330504730098246999318902339047954824815905392253731978951072811743163852490523365311489615271814303943938919804416592338572854528368245052973085109860533255373605828708903247586260394240 (-210161609085080581646977/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_13 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902931950124151946898291211477287030424257993299254937405427880093909733370909354492350542290824133995908055175390105113312053643086423091292050496642189705334423801289943536946592820014984158569174093649214528804689398997091784784323345745682690 (-13134613981024145437233/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0650_14 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3902812603084576343119328161483514061526872168084491219879486674482498663037426436081539440333901358360411918663947243987855885695836811251046685721717959587640164583759108930682038795289755156946255804350958631901149177018410906887252611883819138 (-210147399714245452516569/46750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0650 : ChartTree 88 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0650_0)
            (.leaf leaf_relativeHlawka330Band2Box0650_1))
          (.leaf leaf_relativeHlawka330Band2Box0650_2))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0650_3)
          (.leaf leaf_relativeHlawka330Band2Box0650_4)))
      (.leaf leaf_relativeHlawka330Band2Box0650_5))
    (.split 0 true
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0650_6)
            (.leaf leaf_relativeHlawka330Band2Box0650_7))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0650_8)
              (.leaf leaf_relativeHlawka330Band2Box0650_9))
            (.leaf leaf_relativeHlawka330Band2Box0650_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0650_11)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0650_12)
            (.leaf leaf_relativeHlawka330Band2Box0650_13))))
      (.leaf leaf_relativeHlawka330Band2Box0650_14))

private def supportIndex_relativeHlawka330Band2Box0650 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0650_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0650.support (supportIndex_relativeHlawka330Band2Box0650 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0650_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band2Box0650.support (supportIndex_relativeHlawka330Band2Box0650 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0650 : ∀ j, ((model_relativeHlawka330Band2Box0650.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0650 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0650_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0650 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0650_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0650_0_valid : leaf_relativeHlawka330Band2Box0650_0.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0650_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_1_valid : leaf_relativeHlawka330Band2Box0650_1.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0650_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_2_valid : leaf_relativeHlawka330Band2Box0650_2.Valid model_relativeHlawka330Band2Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0650_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_3_valid : leaf_relativeHlawka330Band2Box0650_3.Valid model_relativeHlawka330Band2Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0650_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_4_valid : leaf_relativeHlawka330Band2Box0650_4.Valid model_relativeHlawka330Band2Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0650_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_5_valid : leaf_relativeHlawka330Band2Box0650_5.Valid model_relativeHlawka330Band2Box0650 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0650_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_6_valid : leaf_relativeHlawka330Band2Box0650_6.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0650_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_7_valid : leaf_relativeHlawka330Band2Box0650_7.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0650_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_8_valid : leaf_relativeHlawka330Band2Box0650_8.Valid model_relativeHlawka330Band2Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0650_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_9_valid : leaf_relativeHlawka330Band2Box0650_9.Valid model_relativeHlawka330Band2Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0650_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_10_valid : leaf_relativeHlawka330Band2Box0650_10.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0650_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_11_valid : leaf_relativeHlawka330Band2Box0650_11.Valid model_relativeHlawka330Band2Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0650_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_12_valid : leaf_relativeHlawka330Band2Box0650_12.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0650_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_13_valid : leaf_relativeHlawka330Band2Box0650_13.Valid model_relativeHlawka330Band2Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0650_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0650_14_valid : leaf_relativeHlawka330Band2Box0650_14.Valid model_relativeHlawka330Band2Box0650 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0650_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0650 : tree_relativeHlawka330Band2Box0650.Valid model_relativeHlawka330Band2Box0650 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0650_0_valid,leaf_relativeHlawka330Band2Box0650_1_valid⟩,leaf_relativeHlawka330Band2Box0650_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0650_3_valid,leaf_relativeHlawka330Band2Box0650_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0650_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0650_6_valid,leaf_relativeHlawka330Band2Box0650_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0650_8_valid,leaf_relativeHlawka330Band2Box0650_9_valid⟩,leaf_relativeHlawka330Band2Box0650_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0650_11_valid,⟨leaf_relativeHlawka330Band2Box0650_12_valid,leaf_relativeHlawka330Band2Box0650_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0650_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0650 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0650.orders model_relativeHlawka330Band2Box0650.signs := by
    simpa only [model_relativeHlawka330Band2Box0650,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0650.orders model_relativeHlawka330Band2Box0650.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0650.orders model_relativeHlawka330Band2Box0650.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0650.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0650_0_valid
    · exact cap_relativeHlawka330Band2Box0650_1_valid
    · exact cap_relativeHlawka330Band2Box0650_2_valid
    · exact cap_relativeHlawka330Band2Box0650_3_valid
    · exact cap_relativeHlawka330Band2Box0650_4_valid
    · exact cap_relativeHlawka330Band2Box0650_5_valid
    · exact cap_relativeHlawka330Band2Box0650_6_valid
    · exact cap_relativeHlawka330Band2Box0650_7_valid
  have hExtra : model_relativeHlawka330Band2Box0650.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0650.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0650,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0650.signs i (model_relativeHlawka330Band2Box0650.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0650 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0650,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0650 valid_relativeHlawka330Band2Box0650
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0650 p ha hb X h he ht

#print axioms solution
