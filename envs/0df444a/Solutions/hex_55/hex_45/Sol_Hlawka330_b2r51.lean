-- Prove2me | solution 1 for Hlawka330.b2r51
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:16:22.02913+00:00
-- url     : https://prove2.me/submissions/a80ab5ed-4a87-4b52-8694-b86cf7a36887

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0510_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_0_valid : cap_relativeHlawka330Band2Box0510_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_1_valid : cap_relativeHlawka330Band2Box0510_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_2_valid : cap_relativeHlawka330Band2Box0510_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_2) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_3_valid : cap_relativeHlawka330Band2Box0510_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_4_valid : cap_relativeHlawka330Band2Box0510_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_4) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_5_valid : cap_relativeHlawka330Band2Box0510_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_5) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_6_valid : cap_relativeHlawka330Band2Box0510_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_6) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_7_valid : cap_relativeHlawka330Band2Box0510_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_8_valid : cap_relativeHlawka330Band2Box0510_8.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_8) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311490334103/312500000000:ℚ),(1132483/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_9_valid : cap_relativeHlawka330Band2Box0510_9.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_9) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(647231063/200000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(647231063/200000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(994160744431/1000000000000:ℚ),(2525671/100000000:ℚ),(365191/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_10_valid : cap_relativeHlawka330Band2Box0510_10.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_10) (p:=(137/40:ℚ)) (caps:=![⟨(647231063/200000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(647231063/200000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(311490334103/312500000000:ℚ),(1829077/100000000:ℚ),(1132483/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_11_valid : cap_relativeHlawka330Band2Box0510_11.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_11) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(647231063/200000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(647231063/200000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0510_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(994160744431/1000000000000:ℚ),(365191/20000000:ℚ),(2525671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0510_12_valid : cap_relativeHlawka330Band2Box0510_12.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0510_12) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(647231063/200000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(647231063/200000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0510 : ChartReplay 128 108 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 256281987130429987525276342120069545527969660797584635500357309069531320814501220030784732718597767546309871319205731153556661997357519294122092269139351219500558271150565103371693910314546576459150119141985672244631325146420378941475083411764052316966728177959579427079219416797372681860717590900786640806235039519700085196751546343990410958182321351107890081579975761393630370084288857697995316688729628697125568803160457651722326431930725328153500027379760464588639979455701401702451223951397039283512429367753923892353381970570453038186665538112976914753655791148833298937884535001060908757904912736980521519831887460387850595540507406936089164764457520548069856635599188565306233573449188064335872166520812485086382839344069232156137987541618393437856792765226060104488393244604712265139379159828134762124524392428194641604969103271580986732486099566863380141333446906942571356819995227243853546708422518162520075380100503631417355749525292288859189211951764393379350240658531118486879844012164007201901918298338638956325406976435620324357961004957748471516407607723306928005104568999607854323547870379406692578269239812152640948258296161069849675746339702353952618787555096276391364429093124074719818534549764188914021540865218774144434187928163708789824243233074180192769529402498428475868582469047114772991471244840328148388179063928107866348114516019813803627411173704777815624569440088053403143142648094269120957122905887612812348401297103246133388705430806394733334519179440165728191812549241554729194940289131173895209488845176190594922254026086548225102957736292284952967547982770891109236306416474484094783665584213538377548816598022319867967736148283987655170554222796805894622356678633278810015795746901830242816628033806719067904160061715588156371020339118899602528958168057592729301707095145226963456399887477208428891178790748000336295891349877392237571268669844150953483613673210798404858519097166216736475855054099217924781961651459910503254302560728019666884752264600975522050754758585965635187353638384327492576670324273696237189898603178983709287217676815856076570665259788542105955530553731066268407847674685803720574413949076972264061050643089023024044629211590923342385362379690471294797685860118588104598824606666434326800105051986522102169984680100750552752658550916286170747858285687438575495818085602700326561841859416370151776731412056305432262434398805475215189666465210342409712114388121352565249000046835915002567168437063559816149837692794862017770002964006607306973092438431048030337503388242669788471645521119222229964111474124733183612832657644600255249736836121483151793075908644048651883620024744982407887782863583244421744344601351592205736808330259841259631158129444122661499243562373245864671120730693998785626113225396811961600477678654358832920001433 j.val
  caps := ![cap_relativeHlawka330Band2Box0510_0,cap_relativeHlawka330Band2Box0510_1,cap_relativeHlawka330Band2Box0510_2,cap_relativeHlawka330Band2Box0510_3,cap_relativeHlawka330Band2Box0510_4,cap_relativeHlawka330Band2Box0510_5,cap_relativeHlawka330Band2Box0510_6,cap_relativeHlawka330Band2Box0510_7,cap_relativeHlawka330Band2Box0510_8,cap_relativeHlawka330Band2Box0510_9,cap_relativeHlawka330Band2Box0510_10,cap_relativeHlawka330Band2Box0510_11,cap_relativeHlawka330Band2Box0510_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0510_0 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3873375507305647396287904862505104771728291690924713677923331025402052478239434276365659113878836940438823714171296628870951251020804820622223748939821898768011586089612524899496098754137543130446752622150223294088533799341659289570323982213296384 (-51950986476764354033523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_1 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3870078721154147139631760709736530989422964511648267267204775299966156118905094762223103889931882301500381819004670950642031592133030174615491471875448035132627535134382081700297060200740300287291036867255830344344585582232941399456567890925957376 (-103813539120831847143069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_2 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879122918995887686699841199517592208681292488909577651735225015289503335540272722616675254532932307129349243977214119813786528894127166655675717582746706475515575485212422034632764912119246415646266115989107584175323917156418776177634280767860995 (-104056144811242920865023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_3 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879151492479609942131985428355435872951505931118196235451702086434463539737528520635154672193615905995196609627354700637723527172552238889399274926017172427572075908389197932491641929675231016727755213441897857098210088454636378453603748402540805 (-52028455938273831424869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_4 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879453793165188209249953721300314027564718139075383728302919691016682219968523635602993490998940674952106390248706855753853294023933851384879563217391614935434460118899458605836948796382693196016772824152963179354617418404107494782144270593413249 (-104065021738851416706069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_5 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879714601089080771533031762295974788691005169053582671656115478374893962826750696996334009548963986098922621394218702557383177825667726615544995549306081541079495794530084146480998307365499452213533184527716624014907450741409478654073645653668101 (-52036009021426042852023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_6 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3880031201539985195192949080314305173686282260261601896643699346993310608755252464230213819848938259438230108584479950028379224583548377511799041053544348194834093251252422555649282968088186139794467954332962660605973118570075799327631302322749569 (-104080510888839500275023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_7 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3876588057681069516908880469886990101270412371521614949085892647435738585235156415587646954022101158156576804241651473812208436806254221127295092398989713131939339976594813273162766453526923910394466914860100167855281813357838165223611777646293121 (-103988149532047877600331/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_8 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3880396509752567766237060827095001846593794480716658752777875111836420248355232817657146211014828772406020456097819145227168484392724769821057533411797336293777966508100537841896137771704870838844574382945621429767042324752155118170215423927759112 (-6505644455746166662377/1455625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_9 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3878675042010835600226041678341912228946066832552854827667255010465659561723737322900698983945951022826108241435784201819566266305554265198541748712626995462476004805858434791616323304914573990926279127909398762227295145965371731320760566095130888 (-104044131297835087006143/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_10 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3880383981178574567773863585381355852195947190209575581324594978073391670930427764806590016388436537812298229637670683941852510687667747557391941634002142642362970549470238771714643639586007071543703841428663976757527390613958038477180108538757249 (-104089973231808405050907/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_11 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3878953249284888881732398158839939161660910103723426387792926156833290049638247711778695973903543725675386743445036024817001370914115621321005319084322560162902987678811916418369672478967245567995794316473819563432508097709215400984427406753173633 (-10405159523238700187571/2329000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_12 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3878180645206341055504515066455802335823110959581982502686787809240830295927226985768534018675580652873050853097798144978367149232670599153227175895098117214076322589805864847696832803111913891645028490264318278735764356768504595515708988601250053 (-104030870015614278405069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_13 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879629401576541591224523602355726427086899221560033442735556078226025343948457267512763448328627309529575396909423842073070975973829821334449754386240397902933140507121871917622970097552950674800667214796155690125755053491555850745668164604506373 (-20813946390975560465343/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_14 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3880496894626100406327881650516475619861855069124920162193930264123294237775270888372490742905576490898430008271622451778606921762518524741098942498690707414105856376614470587393868310138920963575453499269965971234882236172965555307432144518361351 (-104093002549360800554907/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_15 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3878967991848048550265397657623638979571539904534079328102472767849705332606366333184587339092738198062019772415513216238144776493248373238844567892050123519180393612842534992798895690988939419083006756928895914895765318175184291028565175618941056 (-10405198981837599873471/2329000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_16 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3880174407568703470779242391500369604986894547755644753094398034642891379610492513379591861176248953955712354089669184019872198737840236053427055667233776673075020748345719580537253767394498364488963040619249454386029330332433191023631331728404740 (-26021087943986733547269/5822500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_17 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3878941866775876692752889032822227988567103533806067834099320811031120268367204776553403410168718652196422155013305916636868487318359364921352061757847405043811530640479977941815071210373360673196181022894960832907809503992001629449138510983966980 (-104051291756896386213687/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0510_18 : ReplayLeaf 108 13 := (decodeReplayLeaf 16 3879779718417526807061094114841100429362461278690399892186087329745956871517645816097015703878084904590564756056557526815349276659501141049236006961973057920808396946617141484248465240140995314612486589529569423707193073607442584636575482549743876 (-104073764490322233731379/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0510 : ChartTree 108 13 :=
  .split 1 true
    (.split 2 true
      (.leaf leaf_relativeHlawka330Band2Box0510_0)
      (.split 2 false
        (.leaf leaf_relativeHlawka330Band2Box0510_1)
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0510_2)
          (.leaf leaf_relativeHlawka330Band2Box0510_3))))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0510_4)
        (.leaf leaf_relativeHlawka330Band2Box0510_5))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0510_6)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0510_7)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band2Box0510_8)
                (.leaf leaf_relativeHlawka330Band2Box0510_9))
              (.split 1 true
                (.leaf leaf_relativeHlawka330Band2Box0510_10)
                (.leaf leaf_relativeHlawka330Band2Box0510_11)))))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0510_12)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0510_13)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band2Box0510_14)
                (.leaf leaf_relativeHlawka330Band2Box0510_15))
              (.split 2 true
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0510_16)
                  (.leaf leaf_relativeHlawka330Band2Box0510_17))
                (.leaf leaf_relativeHlawka330Band2Box0510_18)))))))

private def supportIndex_relativeHlawka330Band2Box0510 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0510_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0510.support (supportIndex_relativeHlawka330Band2Box0510 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0510_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band2Box0510.support (supportIndex_relativeHlawka330Band2Box0510 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0510 : ∀ j, ((model_relativeHlawka330Band2Box0510.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0510 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0510_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0510 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0510_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0510_0_valid : leaf_relativeHlawka330Band2Box0510_0.Valid model_relativeHlawka330Band2Box0510 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0510_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_1_valid : leaf_relativeHlawka330Band2Box0510_1.Valid model_relativeHlawka330Band2Box0510 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0510_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_2_valid : leaf_relativeHlawka330Band2Box0510_2.Valid model_relativeHlawka330Band2Box0510 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0510_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_3_valid : leaf_relativeHlawka330Band2Box0510_3.Valid model_relativeHlawka330Band2Box0510 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0510_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_4_valid : leaf_relativeHlawka330Band2Box0510_4.Valid model_relativeHlawka330Band2Box0510 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0510_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_5_valid : leaf_relativeHlawka330Band2Box0510_5.Valid model_relativeHlawka330Band2Box0510 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0510_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_6_valid : leaf_relativeHlawka330Band2Box0510_6.Valid model_relativeHlawka330Band2Box0510 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0510_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_7_valid : leaf_relativeHlawka330Band2Box0510_7.Valid model_relativeHlawka330Band2Box0510 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0510_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_8_valid : leaf_relativeHlawka330Band2Box0510_8.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0510_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_9_valid : leaf_relativeHlawka330Band2Box0510_9.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0510_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_10_valid : leaf_relativeHlawka330Band2Box0510_10.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0510_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_11_valid : leaf_relativeHlawka330Band2Box0510_11.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0510_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_12_valid : leaf_relativeHlawka330Band2Box0510_12.Valid model_relativeHlawka330Band2Box0510 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0510_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_13_valid : leaf_relativeHlawka330Band2Box0510_13.Valid model_relativeHlawka330Band2Box0510 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0510_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_14_valid : leaf_relativeHlawka330Band2Box0510_14.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0510_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_15_valid : leaf_relativeHlawka330Band2Box0510_15.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0510_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_16_valid : leaf_relativeHlawka330Band2Box0510_16.Valid model_relativeHlawka330Band2Box0510 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0510_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_17_valid : leaf_relativeHlawka330Band2Box0510_17.Valid model_relativeHlawka330Band2Box0510 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0510_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0510_18_valid : leaf_relativeHlawka330Band2Box0510_18.Valid model_relativeHlawka330Band2Box0510 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0510) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0510_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0510 : tree_relativeHlawka330Band2Box0510.Valid model_relativeHlawka330Band2Box0510 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0510_0_valid,⟨leaf_relativeHlawka330Band2Box0510_1_valid,⟨leaf_relativeHlawka330Band2Box0510_2_valid,leaf_relativeHlawka330Band2Box0510_3_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0510_4_valid,leaf_relativeHlawka330Band2Box0510_5_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0510_6_valid,⟨leaf_relativeHlawka330Band2Box0510_7_valid,⟨⟨leaf_relativeHlawka330Band2Box0510_8_valid,leaf_relativeHlawka330Band2Box0510_9_valid⟩,⟨leaf_relativeHlawka330Band2Box0510_10_valid,leaf_relativeHlawka330Band2Box0510_11_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0510_12_valid,⟨leaf_relativeHlawka330Band2Box0510_13_valid,⟨⟨leaf_relativeHlawka330Band2Box0510_14_valid,leaf_relativeHlawka330Band2Box0510_15_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0510_16_valid,leaf_relativeHlawka330Band2Box0510_17_valid⟩,leaf_relativeHlawka330Band2Box0510_18_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0510 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0510.orders model_relativeHlawka330Band2Box0510.signs := by
    simpa only [model_relativeHlawka330Band2Box0510,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0510.orders model_relativeHlawka330Band2Box0510.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0510.orders model_relativeHlawka330Band2Box0510.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0510.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0510_0_valid
    · exact cap_relativeHlawka330Band2Box0510_1_valid
    · exact cap_relativeHlawka330Band2Box0510_2_valid
    · exact cap_relativeHlawka330Band2Box0510_3_valid
    · exact cap_relativeHlawka330Band2Box0510_4_valid
    · exact cap_relativeHlawka330Band2Box0510_5_valid
    · exact cap_relativeHlawka330Band2Box0510_6_valid
    · exact cap_relativeHlawka330Band2Box0510_7_valid
    · exact cap_relativeHlawka330Band2Box0510_8_valid
    · exact cap_relativeHlawka330Band2Box0510_9_valid
    · exact cap_relativeHlawka330Band2Box0510_10_valid
    · exact cap_relativeHlawka330Band2Box0510_11_valid
    · exact cap_relativeHlawka330Band2Box0510_12_valid
  have hExtra : model_relativeHlawka330Band2Box0510.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0510.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0510,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0510.signs i (model_relativeHlawka330Band2Box0510.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0510 p (137/40 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0510,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0510 valid_relativeHlawka330Band2Box0510
private def model_relativeHlawka330Band2Box0511 : ChartReplay 128 70 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 460292367312273475522451920168280210902645034272694350901337413302947762228413438410050573099818134086204891546404263846097928356928616081019261415611003699620426331980715846514428829059540770634880073028927742836868959327020107077545595349418390028391804175178087740088546337776991413700369663244680124758487687324734607651528376912969900673705817331611398065790120445506413553265849923472189154958733456021389623808408151871640603961972616950107608826302815341926155673640594427597242001133884582269945302581568278228989458139516733698673503093456268431438005567324226806750255341684875149361502284729492615483039998739202996002559121177751019660473487505307799089811616342763278788034088165800612688979306751339403669112567794082694620492853875363015942068543396507663659001553217537044433331869905400020213480787967784849256653242515495697746925616789580342649199077679995005926348645597925684815161356472093474079114463525466811311896171798342795457324157088352521773132594578509906786017230300235627505625543706845528286751086390314262253504512716186217626045764262216806325939294783436459670311689234855460880003880335879998177710097211350372405497921872555806426540543762773585097581849920701252280610736286004222297467109790155110188133186822486332359564518912581982158195180188728809575933318534041653369665545334150532156374767078730031678972139812680838214929620839900982083585045386931163740962401529338978951902811404951125537780826250241202207798329216219529755382317899898765228703913205586340467362727389351984210925659644652989510630920072875852284600681576126705168489577064711476975405440936042760841414282173267746916772155362850273782180878611719841513048355350661373658720173505446483567893764309446096180234555282070860669073058999443299316551488905649409132455053944870170502456035700180 j.val
  caps := ![cap_relativeHlawka330Band2Box0510_3,cap_relativeHlawka330Band2Box0510_8,cap_relativeHlawka330Band2Box0510_7,cap_relativeHlawka330Band2Box0510_1,cap_relativeHlawka330Band2Box0510_5,cap_relativeHlawka330Band2Box0510_6,cap_relativeHlawka330Band2Box0510_0,cap_relativeHlawka330Band2Box0510_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0511_0 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3879626093616256779629000122350456001278699698764873693508683614007448462085937278513422899575276818962486481069585790047782914684240060954598961535423135826478888602693313466429786772271219145336338939706959608299233710333536016105885283812622465 (-52034821760562783071097/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_1 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3879624061955609140436417903038278196974908422834653277363829405261429375284028566508476714378988183995290241451079295760481703213822015253473061198806919899018555797252544656983377448642872537590824882124150665203211007120578732501539989244678273 (-52034794502562673366023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_2 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3867862127293842071806465664617408661672000620948763379866781790747713264095491717363850808460722336436850518505697260025017853141131140732605036638651431569855128021641777439442149156639926289065795555172919866948536230290095215138988931359834241 (-103754082398762295169023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_3 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3880400104229097956724052424729149924156321410168911895795515670743474878803744318810835922763062803140733056125856603293769222273772025460792575344795847455114840575532269616157545137798196452439451074812239375798822852938351954675629652260937857 (-104090406105569925888069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_4 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3879421625204935839640467436228218787627226496061598152901894984067934005112505311351283811920871884125677499093460412071279653842726611656973568722152494227438154866295111079279050511657476901600277341071466776526742788764897949631603533751189632 (-104064159032425302762069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_5 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3879956342659203670128780643578290985164179457427987696106243571275752699580949048091896912802323936213690771070255430614199567488267077222193090899733019480849843498653722622160971421193288806924164783414643575030156624993635894475181123973001479 (-104078502406759903801863/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_6 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3880120177857573832215438076604723233991062245250214793024288621903492675789761931838204343644067536259513200585814789835996201810139557904182423525719308246576263950638860305645069739121143413869380999849003773589774686363330065519823326799311111 (-52041449293257139677369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_7 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3876090040353114107137988034260162613127878885732499495545353800346379360820998599034368181736764587713240318753212401337410305825934409050105213080960389115569809898362213026403728288173133211691346394718899313022161798314532056260759518585663748 (-51987394310008886969523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_8 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3877867404809584507982130188736063150924939145598988833503402324975314439053145355947716644799424065460636559157600785138078074773489630814552888696257475343364631677384901256192629224675695053680732699506218488994293927190984723665806767820365952 (-104022465863782765629069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_9 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3879591034446621174373649582885742919039398777471713421600545416192509358893438969068979946998405360030687194876430454593270840799777486620257321828684708816944662461929693964821052031296857972813767863858339517616410938155968311118392042794365191 (-2601717570405196831071/582250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_10 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3873464561764030464663318821839307957832038320119666031040766984171249780079286812966547653238251929987307328600265105420875890352319272176222996168045745936995340191399511820625113199947825370541624688376293523148345171854439969043367019455033607 (-51952180373558508997869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0511_11 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3876117728241169667908354639036286852710324813881284892918961265062644243862479092899512558096197731725620454985540572695472349406660795005426340016094067578704828814044573161527041048604314360886212136369697035588983583408990834382686584458293508 (-51987765748434829729023/11645000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0511 : ChartTree 70 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0511_0)
          (.leaf leaf_relativeHlawka330Band2Box0511_1))
        (.leaf leaf_relativeHlawka330Band2Box0511_2))
      (.leaf leaf_relativeHlawka330Band2Box0511_3))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0511_4)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0511_5)
            (.leaf leaf_relativeHlawka330Band2Box0511_6)))
        (.leaf leaf_relativeHlawka330Band2Box0511_7))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0511_8)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0511_9)
            (.leaf leaf_relativeHlawka330Band2Box0511_10)))
        (.leaf leaf_relativeHlawka330Band2Box0511_11)))

private def supportIndex_relativeHlawka330Band2Box0511 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0511_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0511.support (supportIndex_relativeHlawka330Band2Box0511 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0511_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band2Box0511.support (supportIndex_relativeHlawka330Band2Box0511 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0511 : ∀ j, ((model_relativeHlawka330Band2Box0511.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0511 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0511_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0511 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0511_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0511_0_valid : leaf_relativeHlawka330Band2Box0511_0.Valid model_relativeHlawka330Band2Box0511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0511_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_1_valid : leaf_relativeHlawka330Band2Box0511_1.Valid model_relativeHlawka330Band2Box0511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0511_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_2_valid : leaf_relativeHlawka330Band2Box0511_2.Valid model_relativeHlawka330Band2Box0511 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0511_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_3_valid : leaf_relativeHlawka330Band2Box0511_3.Valid model_relativeHlawka330Band2Box0511 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0511_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_4_valid : leaf_relativeHlawka330Band2Box0511_4.Valid model_relativeHlawka330Band2Box0511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0511_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_5_valid : leaf_relativeHlawka330Band2Box0511_5.Valid model_relativeHlawka330Band2Box0511 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0511_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_6_valid : leaf_relativeHlawka330Band2Box0511_6.Valid model_relativeHlawka330Band2Box0511 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0511_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_7_valid : leaf_relativeHlawka330Band2Box0511_7.Valid model_relativeHlawka330Band2Box0511 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0511_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_8_valid : leaf_relativeHlawka330Band2Box0511_8.Valid model_relativeHlawka330Band2Box0511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0511_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_9_valid : leaf_relativeHlawka330Band2Box0511_9.Valid model_relativeHlawka330Band2Box0511 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0511_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_10_valid : leaf_relativeHlawka330Band2Box0511_10.Valid model_relativeHlawka330Band2Box0511 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0511_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0511_11_valid : leaf_relativeHlawka330Band2Box0511_11.Valid model_relativeHlawka330Band2Box0511 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0511) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0511_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0511 : tree_relativeHlawka330Band2Box0511.Valid model_relativeHlawka330Band2Box0511 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0511_0_valid,leaf_relativeHlawka330Band2Box0511_1_valid⟩,leaf_relativeHlawka330Band2Box0511_2_valid⟩,leaf_relativeHlawka330Band2Box0511_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0511_4_valid,⟨leaf_relativeHlawka330Band2Box0511_5_valid,leaf_relativeHlawka330Band2Box0511_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0511_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0511_8_valid,⟨leaf_relativeHlawka330Band2Box0511_9_valid,leaf_relativeHlawka330Band2Box0511_10_valid⟩⟩,leaf_relativeHlawka330Band2Box0511_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0511 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0511.orders model_relativeHlawka330Band2Box0511.signs := by
    simpa only [model_relativeHlawka330Band2Box0511,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0511.orders model_relativeHlawka330Band2Box0511.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0511.orders model_relativeHlawka330Band2Box0511.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0511.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0510_3_valid
    · exact cap_relativeHlawka330Band2Box0510_8_valid
    · exact cap_relativeHlawka330Band2Box0510_7_valid
    · exact cap_relativeHlawka330Band2Box0510_1_valid
    · exact cap_relativeHlawka330Band2Box0510_5_valid
    · exact cap_relativeHlawka330Band2Box0510_6_valid
    · exact cap_relativeHlawka330Band2Box0510_0_valid
    · exact cap_relativeHlawka330Band2Box0510_4_valid
  have hExtra : model_relativeHlawka330Band2Box0511.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0511.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0511,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0511.signs i (model_relativeHlawka330Band2Box0511.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0511 p (137/40 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0511,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0511 valid_relativeHlawka330Band2Box0511
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0510 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0511 p ha hb X h he ht

#print axioms solution
