-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:22.094304+00:00
-- url     : https://prove2.me/submissions/0b18b9a9-b296-4774-8bdf-940618921478

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private def model_Hlawka330_advB2Span2Cap64p19_0 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1030104206983638729872500220308692104779432442620058043785344056998166725412181618397985966827437007543789828574036062999838427710 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_0_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 1165567204488507548534001141178238391657739688231400426378416416024893552876574956521959337367615556504961034182061926613076777973517434851616411889487112426519550107109520409458365669964074224246043792027809290432406136940751476977950846273175552 (-220743447367428248649/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_0 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p19_0_0

private theorem support_Hlawka330_advB2Span2Cap64p19_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_0_0.Valid model_Hlawka330_advB2Span2Cap64p19_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p19_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_0 : tree_Hlawka330_advB2Span2Cap64p19_0.Valid model_Hlawka330_advB2Span2Cap64p19_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p19_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_0.orders model_Hlawka330_advB2Span2Cap64p19_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_0.orders model_Hlawka330_advB2Span2Cap64p19_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_0.orders model_Hlawka330_advB2Span2Cap64p19_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p19_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_0.signs i (model_Hlawka330_advB2Span2Cap64p19_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_0 valid_Hlawka330_advB2Span2Cap64p19_0
private def cap_Hlawka330_advB2Span2Cap64p19_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_0_valid : cap_Hlawka330_advB2Span2Cap64p19_1_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p19_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_1_valid : cap_Hlawka330_advB2Span2Cap64p19_1_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p19_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_2_valid : cap_Hlawka330_advB2Span2Cap64p19_1_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p19_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_3_valid : cap_Hlawka330_advB2Span2Cap64p19_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p19_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_4_valid : cap_Hlawka330_advB2Span2Cap64p19_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p19_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p19_1_5_valid : cap_Hlawka330_advB2Span2Cap64p19_1_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p19_1_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p19_1 : ChartReplay 128 22 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 75097445445373560983598313435337545662995424785532877620658105199150498168922793763086072891380598626012655397785406089951500983954775717561539106718502395110067296512801206719345743020372187112163727514094241816111549911097503359119806102925262591975493726350333894712951319919868175021677418510542466940660970196455175069678730999302830751137802564338417699193374657951438625673519590129050341115849948655324334677021733778961417362840549540696257229874963190913605623930746465825495637462711967924876524545171328441615316559144324456915678921778965486357052015016283 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p19_1_0,cap_Hlawka330_advB2Span2Cap64p19_1_1,cap_Hlawka330_advB2Span2Cap64p19_1_2,cap_Hlawka330_advB2Span2Cap64p19_1_3,cap_Hlawka330_advB2Span2Cap64p19_1_4,cap_Hlawka330_advB2Span2Cap64p19_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_1_0 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 838714629299191094708539418882555163234395458458835799350394412572980372850652352370203702927286461061363043426848400668556883063458990190237241624549716599191897078389637147188205221497509622666907553571013974891460802974332281496114175079579777 (-2206300308857329391553/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_1_1 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 749347894256019308006908729281645924301671609455235362122779715100797035426647688452913692517462663330962859646623674578498890287532904104993516458342223273667829868999280361309845743779577902624114943633176875676004869504080353898639812067913857 (-10989946134363832833/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_1_2 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 792853640939588994809989578465659566939535782983043650821216351731388156424189508281281363674378600777981821790255511293097765697476525625414931638663262796872053254567617435625117877092529047037702819247160970811793622414943790258982880831348865 (-2082264595564363332873/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_1_3 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1297489389970838509628305530858595534109497987836645510056303163560972590077355295902196141826224940908161964678038470027569320060724820518962091973259394772750543024587283841797439525847586925086600736459080429276138980551603159988944587405570181 (-2134005309702010214937/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_1_4 : ReplayLeaf 22 6 := (decodeReplayLeaf 13 26579364469273017129405001099699030202826133396898939012651380463366145751408244905032184324697438450598659327640704392149305420968698305152295026023054926721301325564728398978847141248400805425967621 (-2164720911412764437013/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_1 : ChartTree 22 6 :=
  .split 2 true
    (.leaf leaf_Hlawka330_advB2Span2Cap64p19_1_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p19_1_1)
      (.split 2 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p19_1_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p19_1_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p19_1_4))))

private theorem support_Hlawka330_advB2Span2Cap64p19_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_1_0.Valid model_Hlawka330_advB2Span2Cap64p19_1 ((tailRatioRanges (1:ℚ)).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p19_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p19_1_1.Valid model_Hlawka330_advB2Span2Cap64p19_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p19_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p19_1_2.Valid model_Hlawka330_advB2Span2Cap64p19_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p19_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p19_1_3.Valid model_Hlawka330_advB2Span2Cap64p19_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p19_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p19_1_4.Valid model_Hlawka330_advB2Span2Cap64p19_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p19_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_1 : tree_Hlawka330_advB2Span2Cap64p19_1.Valid model_Hlawka330_advB2Span2Cap64p19_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p19_1_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_1_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_1_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_1_3_valid,leaf_Hlawka330_advB2Span2Cap64p19_1_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_1.orders model_Hlawka330_advB2Span2Cap64p19_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_1.orders model_Hlawka330_advB2Span2Cap64p19_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_1.orders model_Hlawka330_advB2Span2Cap64p19_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p19_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_1.signs i (model_Hlawka330_advB2Span2Cap64p19_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_1 valid_Hlawka330_advB2Span2Cap64p19_1

private def model_Hlawka330_advB2Span2Cap64p19_2 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1117351959908795421342991177679544153571264990727245405357552005283971809667762110793760855588229625655273426048828468815291407826 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_2_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 1328543843906779742899605440983010927869709793391833469410826737384436797914501465425245962623882549864120502920777951948067666892262541648315194552799194729570987514251699709964621230378059882977862031262404232469289543838033882337929078492778496 (-27410089773838099527/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_2 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p19_2_0

private theorem support_Hlawka330_advB2Span2Cap64p19_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_2_0.Valid model_Hlawka330_advB2Span2Cap64p19_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p19_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_2 : tree_Hlawka330_advB2Span2Cap64p19_2.Valid model_Hlawka330_advB2Span2Cap64p19_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p19_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_2.orders model_Hlawka330_advB2Span2Cap64p19_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_2.orders model_Hlawka330_advB2Span2Cap64p19_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_2.orders model_Hlawka330_advB2Span2Cap64p19_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p19_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_2.signs i (model_Hlawka330_advB2Span2Cap64p19_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_2 valid_Hlawka330_advB2Span2Cap64p19_2
private def model_Hlawka330_advB2Span2Cap64p19_3 : ChartReplay 128 21 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 925064123173019224148882962865485262777676592223818409904047808274805855795816968877956628148390860753771526178532234840789634898884527056941326676253399236317519923784416445048143002187248503910567841398044220866359406380336335657195567786257221810987572730555421662436753702731700965937964621486870802003663643102187381180426292416105529986064579640492798251699019139156100438612812186416584648217089140513230881539418735676295371395624202766141683590803992550181507123215645011197246477245418023819988789940615344308189869868260340370529187 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p19_1_1,cap_Hlawka330_advB2Span2Cap64p19_1_2,cap_Hlawka330_advB2Span2Cap64p19_1_4,cap_Hlawka330_advB2Span2Cap64p19_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_3_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 902575401681724791550398618759560542724849080867737832089496163058369542611744276372072216858181238539088383684125691051575170513090837313808021221931399411418453475505250576341174771063638765948810245520475661010234479794425127481843502118813825 (-2189545257647589230493/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_3_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1021735294055768907896167109483723692183166808145418135671311043842561772069492874999623680905095963726457181757329144764887958321470436668722207471013148158185186728185225840299720490988499233675616503766607360186426458416761868823060875219648641 (-2190131858411185053651/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_3_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1217715088581060454354634838111934666567235185218807101966348043504713302274832207690467360738607201160954582855192799510854103923121903406056238221014650059671030436413663833541713360839086511849900591324636054943441269027660994463208382820692481 (-2155506576953928548913/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_3_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 1378380088886427815878291894278440540511389093974827435825891064962639041925204687888405144708450831809930973937722307162178108753601321503370681885098305195512053489111611343368098186880533307076762463140100447306886506438721805666016238923399301 (-429639558740331850917/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p19_3_4 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 18463081509940331018334005119972316427078802995772265611779659874912880230183103600196108800786461252381313489085159282346415001756057852970599612428743844391805996327354005462538405864438556474842529142652138100693774364753920957416992315736193 (-1086319904912713869693/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_3 : ChartTree 21 4 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p19_3_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p19_3_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p19_3_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p19_3_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p19_3_4))))

private theorem support_Hlawka330_advB2Span2Cap64p19_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_3_0.Valid model_Hlawka330_advB2Span2Cap64p19_3 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p19_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p19_3_1.Valid model_Hlawka330_advB2Span2Cap64p19_3 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p19_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p19_3_2.Valid model_Hlawka330_advB2Span2Cap64p19_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p19_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p19_3_3.Valid model_Hlawka330_advB2Span2Cap64p19_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p19_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p19_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p19_3_4.Valid model_Hlawka330_advB2Span2Cap64p19_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p19_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_3 : tree_Hlawka330_advB2Span2Cap64p19_3.Valid model_Hlawka330_advB2Span2Cap64p19_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p19_3_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_3_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_3_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p19_3_3_valid,leaf_Hlawka330_advB2Span2Cap64p19_3_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_3.orders model_Hlawka330_advB2Span2Cap64p19_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_3.orders model_Hlawka330_advB2Span2Cap64p19_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_3.orders model_Hlawka330_advB2Span2Cap64p19_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p19_1_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p19_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_3.signs i (model_Hlawka330_advB2Span2Cap64p19_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_3 valid_Hlawka330_advB2Span2Cap64p19_3

private def model_Hlawka330_advB2Span2Cap64p19_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 13442457668853337067835409640726141570605317752744072626658885198475309224817367257425384823235462133472330035151518490688949219824148567137070911352424044967045295825303842577002353053713051478618112 (-1813084851944217877071/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p19_4_0

private theorem support_Hlawka330_advB2Span2Cap64p19_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_4_0.Valid model_Hlawka330_advB2Span2Cap64p19_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p19_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_4 : tree_Hlawka330_advB2Span2Cap64p19_4.Valid model_Hlawka330_advB2Span2Cap64p19_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p19_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_4.orders model_Hlawka330_advB2Span2Cap64p19_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_4.orders model_Hlawka330_advB2Span2Cap64p19_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_4.orders model_Hlawka330_advB2Span2Cap64p19_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p19_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_4.signs i (model_Hlawka330_advB2Span2Cap64p19_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_4 valid_Hlawka330_advB2Span2Cap64p19_4

private def model_Hlawka330_advB2Span2Cap64p19_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p19_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2076006799161156247500011546277769663832592850910053429188326576566215958107172654788323065109208307183501565476954788515793958911843859545181579021491837389999037645698925480043829315441009475521064044521344831261783916850661343177515159326081024 (-96053450985237411/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p19_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p19_5_0

private theorem support_Hlawka330_advB2Span2Cap64p19_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p19_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p19_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p19_5_0.Valid model_Hlawka330_advB2Span2Cap64p19_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p19_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p19_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p19_5 : tree_Hlawka330_advB2Span2Cap64p19_5.Valid model_Hlawka330_advB2Span2Cap64p19_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p19_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p19_5.orders model_Hlawka330_advB2Span2Cap64p19_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p19_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p19_5.orders model_Hlawka330_advB2Span2Cap64p19_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p19_5.orders model_Hlawka330_advB2Span2Cap64p19_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p19_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p19_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p19_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p19_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p19_5.signs i (model_Hlawka330_advB2Span2Cap64p19_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p19_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p19_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p19_5 valid_Hlawka330_advB2Span2Cap64p19_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p19_5 p ha hb X h

#print axioms solution
