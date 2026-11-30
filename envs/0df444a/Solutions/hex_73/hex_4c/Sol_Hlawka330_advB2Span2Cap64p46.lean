-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:05:07.66634+00:00
-- url     : https://prove2.me/submissions/e95d688f-dd97-4d78-9672-696ec99ab1fc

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
private def cap_Hlawka330_advB2Span2Cap64p46_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_0_valid : cap_Hlawka330_advB2Span2Cap64p46_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_1_valid : cap_Hlawka330_advB2Span2Cap64p46_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_2_valid : cap_Hlawka330_advB2Span2Cap64p46_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_3_valid : cap_Hlawka330_advB2Span2Cap64p46_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_4_valid : cap_Hlawka330_advB2Span2Cap64p46_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_5_valid : cap_Hlawka330_advB2Span2Cap64p46_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p46_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p46_0_6_valid : cap_Hlawka330_advB2Span2Cap64p46_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p46_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p46_0 : ChartReplay 128 45 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 6351492966280922166020329225948427443092759012222462976461391620195348107627326669936993755725962578977882509286321112132385095782589340521519197347340700383095818552394976520564692073162865385001450046356270983523636497906508334364025223580888362152624909992856539613264149849346094983488702491622535554915538652991499095053930093623917611304212804157081629703920765283827207741364896314204203848308062994477848565730567188988833147212412631838715742922804032241968206156092005089455683584433068061050257322330446188202857275212677766936955180949994246269919072292693155994343624770110412017847555539902027109227205924933264512396605734809735660777528314484758407833756937704525326141988442308074533660449306762278627860372591352385313467653565845962982699857471076166945009506004376251220467190058805646534837891217281884137095568328809888571775197459349391083591210175946803851505713547076644057793283053180935002666425888981101455593518177747378548792536988364088156320682243712662214019754668284219215076651435763205968651353948392880298731687949918134382703737287325244928216245012649704659475056899073103558872245035620126635800757888502706771080816114200965 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p46_0_0,cap_Hlawka330_advB2Span2Cap64p46_0_1,cap_Hlawka330_advB2Span2Cap64p46_0_2,cap_Hlawka330_advB2Span2Cap64p46_0_3,cap_Hlawka330_advB2Span2Cap64p46_0_4,cap_Hlawka330_advB2Span2Cap64p46_0_5,cap_Hlawka330_advB2Span2Cap64p46_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_0_0 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3232478414493733730688413006187171880462082802133831642527645713148383354956903517890758084628156910590331202989621706976040499116190272689426402745059760998581561367891596227018055480558986906769688947536264130559708119543662240097408805635367045 (-2173930034608084047/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_1 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2727871942213353209107965823099979455253621030305082446201358407705558167853583396571311705109354360563740326785759353748057783531483415902203617266787402431053974858036593461491361062858677470285920345368903192818619845500168281279483763778252933 (-2695697257768596621/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_2 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2836930209472486132385747562001374994475888212367324593017193283810815966018468185902051041257791350153275315121376658757866274443255176009534450089789517939939003728230731906831346272156251397372772445870309851904747444157246150384502258137063557 (-539364955587299793837/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_3 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2446253275510703769776445580536119883103683304364877020721738635890312774549233055895668395650406390719096381845232154670601893950448410963389136370441458376839580414127652696240442792974767593009789628660192558959700643462134840949735365867102337 (-107531239820015658027/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_4 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2458567639540075662632803403629157407855685991317808911917565551551726244326278266969939517228128457222819304794380310918815052417432515452110151363746955555835953725849312089163340894130459692020788678855109108088588980496785434458669437953753217 (-1074390367339692155781/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_5 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3708358533611707625900676181706198735643975088576086352964000437381105919201550374723703224481846871935296967523228446688166658096803518909778557385840983290527597290306727352481145973780986935205303507331749519095801330094627949473759832297238658 (-266947852008464121/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_6 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3743619879528443638515336807710312502628310089764157373823542505075121381928737926894661873611675429427126213299080331310457946076108548607772057090022948292919279839729532447077670806065988326358126323740120212887970196551636177685556151738523778 (-13474307719770597/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_7 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3739800591933492137092497271786437946236086658807619562356335721661807219722319368502729769988257587729774787981577866983565218525272499394513550006151218676485426466568504247885536974979271930962886277462530436157954590159324053837500377344061570 (-107684490489023751/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_8 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3354794647965284972339270275825838971011464584267204072840655819477851599743784366666872280061735446181780129295818148293136200546507344844472312936077903878852605810447036416531637387481798207124294282776209204608156580970113206127032073796432001 (-544931291371617323907/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_9 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3749488826200495349611512665372945848418174952374223579010032947778467851463662933821092901542100747535332345322605480448297699343069404456283692274580732719029143462517589100803135107121362896408165493126870207447897492671022769699784527366221954 (-53981726252879559/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_10 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2507815822949991826771239468610933132410190286122120540377084851463348766615106625362556959924623934557299343350412020384984584227426011765743219596123914197485975357380469170345561188036516962502316967813740951760579445096807409177835425829097601 (-44076219746538471/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_11 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 2042380445173976632563173475046563080555233058426931538575125872436042760562057862006046065336528324218969677512581359849863245683762941885780340122723924976449630526918848578992219135443479799299815922478484645401899366515067835109390993723777154 (-1099541691666750436461/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_12 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 863618412953291300574487470583957947413046915489168728140389648131167528431850130399000033078075865511405999391224285733106189228488424958216626664403145845995577218397617377650508375934742603626354024338356463045483770589540946885018015398449281 (-1085670435710628215217/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_0_13 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 1737029533696765315147607201508618082478102413557173030473880685559338563199092397470069700614099855438664336844673637467140822276486368061728250568062413266907123478513489678595043253256196206833585883252524651381414678063787561451273923404587268 (-1100505830949813265461/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_0 : ChartTree 45 7 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_1))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_4))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_7)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_8)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_9)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_10)
            (.split 0 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_11)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_12))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_0_13))))))

private theorem support_Hlawka330_advB2Span2Cap64p46_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_0.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_1.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p46_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_2.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_3.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_4.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p46_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_5.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_6.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_7.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p46_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_8.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_9.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_10.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p46_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_11.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_12.Valid model_Hlawka330_advB2Span2Cap64p46_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p46_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p46_0_13.Valid model_Hlawka330_advB2Span2Cap64p46_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p46_0_13 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_0 : tree_Hlawka330_advB2Span2Cap64p46_0.Valid model_Hlawka330_advB2Span2Cap64p46_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p46_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p46_0_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_0_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p46_0_7_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_8_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_9_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_0_10_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p46_0_12_valid⟩,leaf_Hlawka330_advB2Span2Cap64p46_0_13_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_0.orders model_Hlawka330_advB2Span2Cap64p46_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_0.orders model_Hlawka330_advB2Span2Cap64p46_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_0.orders model_Hlawka330_advB2Span2Cap64p46_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p46_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_0.signs i (model_Hlawka330_advB2Span2Cap64p46_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_0 valid_Hlawka330_advB2Span2Cap64p46_0

private def model_Hlawka330_advB2Span2Cap64p46_1 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 140614460370316071798632012804248346885227943685539818473009410021629081476552324353501153499832671341738229904483690338449264551600745248190668009481988231 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3765889302589859553144801427980707781242703132919399809251319327386451979834266497122899403384297784390625898010425599719989051431543142109182445864448482950173638601533762593177321835802328832869131177173446256155005610947130445168123591634022434 (-216871384477827207/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_1 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p46_1_0

private theorem support_Hlawka330_advB2Span2Cap64p46_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_1_0.Valid model_Hlawka330_advB2Span2Cap64p46_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p46_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_1 : tree_Hlawka330_advB2Span2Cap64p46_1.Valid model_Hlawka330_advB2Span2Cap64p46_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p46_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_1.orders model_Hlawka330_advB2Span2Cap64p46_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_1.orders model_Hlawka330_advB2Span2Cap64p46_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_1.orders model_Hlawka330_advB2Span2Cap64p46_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p46_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_1.signs i (model_Hlawka330_advB2Span2Cap64p46_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_1 valid_Hlawka330_advB2Span2Cap64p46_1

private def model_Hlawka330_advB2Span2Cap64p46_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3332369151691048922414895571740533955524718911907722489608992933268077079264015371851221493457932335618417758002481965828853436833636408631983563683651690113135583745174877631562185791604786865366141978538079346462169209895513035364570264407871489 (-2199735887476918547953/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p46_2_0

private theorem support_Hlawka330_advB2Span2Cap64p46_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_2_0.Valid model_Hlawka330_advB2Span2Cap64p46_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p46_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_2 : tree_Hlawka330_advB2Span2Cap64p46_2.Valid model_Hlawka330_advB2Span2Cap64p46_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p46_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_2.orders model_Hlawka330_advB2Span2Cap64p46_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_2.orders model_Hlawka330_advB2Span2Cap64p46_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_2.orders model_Hlawka330_advB2Span2Cap64p46_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p46_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_2.signs i (model_Hlawka330_advB2Span2Cap64p46_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_2 valid_Hlawka330_advB2Span2Cap64p46_2

private def model_Hlawka330_advB2Span2Cap64p46_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3570944899633792578023127289794504838445438246667050814807626483899889613625818392031079863658259328083318431158458650506324178088233591753642373581529415203176094686726808237947477929855193469602013177554330752725334000686152227434220842328027137 (-439947182071681307671/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p46_3_0

private theorem support_Hlawka330_advB2Span2Cap64p46_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_3_0.Valid model_Hlawka330_advB2Span2Cap64p46_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p46_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_3 : tree_Hlawka330_advB2Span2Cap64p46_3.Valid model_Hlawka330_advB2Span2Cap64p46_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p46_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_3.orders model_Hlawka330_advB2Span2Cap64p46_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_3.orders model_Hlawka330_advB2Span2Cap64p46_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_3.orders model_Hlawka330_advB2Span2Cap64p46_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p46_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_3.signs i (model_Hlawka330_advB2Span2Cap64p46_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_3 valid_Hlawka330_advB2Span2Cap64p46_3

private def model_Hlawka330_advB2Span2Cap64p46_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2157081363365345462886102954345552444334796354602716311679843851125489382760588284695278384998416831777635529240282141216280486680300450267523500650386697726000724773853524741368282462996454492350713596616219113175652978365093150661246953425047586 (-439947176462177141049/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p46_4_0

private theorem support_Hlawka330_advB2Span2Cap64p46_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_4_0.Valid model_Hlawka330_advB2Span2Cap64p46_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p46_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_4 : tree_Hlawka330_advB2Span2Cap64p46_4.Valid model_Hlawka330_advB2Span2Cap64p46_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p46_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_4.orders model_Hlawka330_advB2Span2Cap64p46_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_4.orders model_Hlawka330_advB2Span2Cap64p46_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_4.orders model_Hlawka330_advB2Span2Cap64p46_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p46_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_4.signs i (model_Hlawka330_advB2Span2Cap64p46_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_4 valid_Hlawka330_advB2Span2Cap64p46_4

private def model_Hlawka330_advB2Span2Cap64p46_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2157081363365345462886102954345552444334796354602716311679843851125489382760588284695278384998416831777635529240282141216280486680300450267523500650386697726000724773853524741368282462996454492350713596616219113175652978365093150661246953425047586 (-2199735873243430018599/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p46_5_0

private theorem support_Hlawka330_advB2Span2Cap64p46_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_5_0.Valid model_Hlawka330_advB2Span2Cap64p46_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p46_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_5 : tree_Hlawka330_advB2Span2Cap64p46_5.Valid model_Hlawka330_advB2Span2Cap64p46_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p46_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_5.orders model_Hlawka330_advB2Span2Cap64p46_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_5.orders model_Hlawka330_advB2Span2Cap64p46_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_5.orders model_Hlawka330_advB2Span2Cap64p46_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p46_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_5.signs i (model_Hlawka330_advB2Span2Cap64p46_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_5 valid_Hlawka330_advB2Span2Cap64p46_5
private def model_Hlawka330_advB2Span2Cap64p46_6 : ChartReplay 128 126 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 4124442122000562574901787558383277673801029602176989793152971903433136040571718114468669565106591551367692710334696471290168304727556611378850077483466232868019731038775473113005559748238650773370427743587775420232119915395563372366878281419534931757622199541353769030192047841014310921229539184728901543574192604250873965472331284993209761760930233421419194206859254803771094906508144889137311805431497771627268630736019620109534262398200962863885197669109769892002398254606602861627950010130758000679085617390894213183729188663169580984450922546170247752264836563114948001126639314472373251715514576738096270838872067240202637590893599714762982460246022814644860092823627972325957447781953919826014355885333911808442552296529299186539151381334449787646212158224856744890852743945705856249964762992288767231158748238843092698464895647312438311576718591525107300742352241519897953524422660065252656404483278132991405600434436373721744163534859299156262918164645993123276655528604377496332512845306186285960093378851859300538633283453020675130755171859879019477421898668411523270617960644204416321652273937749703430292987461159813436913670269366878776623474170607089083528375487598553806982396114266659907816809903978055234608558050569097063128332983888587616989700952732490398581003279178135250094010186343126326053655271347761324177434373329709028046503417229585240712143398772309195116796887683171843287130314945527485750572086978654367226615904781647783170916921647323612785499009795929645726860028315668287949706045885624201435563253362189461066225644459594639928693730935560147070719499500418823660745982852489837517970280741716562517455288368114345080259410783453880469623189419921427152653856042439216570330847688184150637941904388732122478198743729901916753328516063732915980286183375608670342882254875868689302217708869849545916254032774541492625984925618108061926356083645173749808836260079872043680201503572264797149123902962090927787141382627354513197768637518593990853279322088142328901011183352183974593326527696561832003622155092963821513432835250183964554333771108843053295704854494110596732356479107599020639458595057169424165690803916104868829868351216750397181132294785459720806064842444398400841730129615075734960972795478513160342676105159245617359272770966333023446269352155789700454694601485369311631997135072311706023245246035956750611721172012040578851501062138909746052584610953712103374190263236460028955337417617993202864511654729964125385626088816998935053021182886810936050325225955226944282579794763842533923105288047363814708793581828382269508219225671700435535096340042496114874650997124772712729097730564997058022782390365431944492403253096796478670450278236540150757003319904356790716223860761123553764927556794293416458773831659435996449671862946733851055348766088564326137972841547324297615166317576858594018109117237976182556399294714963804399658199583482695145519999015344546970566876739744110966859419904509087245664237414976677696151355451487255121155144531672001987423615589390673350153564516640009230899766742478718550117278841276650996399951752656700622465020666665737685644435234424498838589810812668495468490272988088533968163153817633972942613303443512794595469515689967475495163595071656165367466313391574009226104 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p46_0_0,cap_Hlawka330_advB2Span2Cap64p46_0_3,cap_Hlawka330_advB2Span2Cap64p46_0_4,cap_Hlawka330_advB2Span2Cap64p46_0_1,cap_Hlawka330_advB2Span2Cap64p46_0_2,cap_Hlawka330_advB2Span2Cap64p46_0_5,cap_Hlawka330_advB2Span2Cap64p46_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p46_6_0 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 3685713097048912169819817085607130125986360918714516288115421530619419974185857181091884867834873640881909096851242339305653213063667576486352849653839925661385439409069594355822433890869805469231340859978741170740274238200890240911570698195685505 (-11009643343543131549/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_1 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2232234261908373398260205979751550411890257395275808416271705790831960164929568872674940676519953068327479447059479397438096862665713850023914272251108989315294010233435395523512805857578114898800249526487515254333483514858120162370140224844447873 (-1097018734819365989691/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_2 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2390385915664241213636519280661060028912218869563029824282431995741092771526315920429527379710669875544043615891480093382523014224435287760781081356894927259779798336955143470902211377674332292829041739187813742151933674152338965137251682929918081 (-540827248195998756189/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_3 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1817024817252358130339196270806548284195356762837360084445778419749337506264769852029754314228003883692345214126916009969731047354860384461446747539970891259167188624239399702973584582498690238394194506067561466592886996824846515056490110977712257 (-2206570355381583209157/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_4 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2285654173941722996756980641701878146766017026639439916999487778048800785232032499138676348783247529424023265438841100469260128341429170330158573233893066380129191055704973008545343198391096349056008906376710985598933912172982359379675436094701697 (-540438213073504368243/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_5 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2278212852163148762136003449543900332809560556155164095073097511515177489710846523470161445255790366449079706679680587463911424163581595510456393977283035206148499028907900715536201719633270484614084163744525338561883928690410953558536171545907329 (-21602525996931953133/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_6 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1831134778590165053848837431232405029331324065869305940438435387722879100132610929607418293102359764551733123250560007438728241674293567053557963595474825161605411195914674915946309001084596921958153101117197265155173652407109560968694796875325697 (-2202539793170989162191/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_7 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1314914031702003243503351331877817746727411069059902914729422846610283113385775716507229081417681479232852585211842556223124044145531682817946762504051279312654723958828371398061574514251295227586833387630784664351083528723555894513011348724785409 (-1091498326031046302511/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_8 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2500624525665719654856077850577912901229804567684859465910283456978106540669873972675809917203280363235690765146056895477245232674268056784170202775007220867872275959445998654577786519849216328310477270610712856084391624601736983735902484019609729 (-1083126506698458743319/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_9 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2314309757591573747002810901130430289523836806217820923368172926566897455862998285019393253941893420137404200113656689026270777017372185894209322875175624622970738418958912211896034218917104792080650634763459210485029637370275167045056450170126594 (-21492584736732783/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_10 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1605548140434151619791981200787032047688646863105061831633344433316256150713912773378648188030733299556878069371283198210334771670158344846746177657032195773594010108551626300370937390876473265741376163019214770295681661858182824318941484186996867 (-1092904300612372378251/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_11 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1875743117925915588208055487971395476544817821828853588728096680150208970117767669748538671152479860588608954997822165435826934231084304973616970825265627717288869536727734640550076242663449666097689109438424669771668596986937388934231514959302913 (-217802392366123305579/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_12 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1347620642495278347115782751210559705138176325759862492610467272797257647667709711463638481441222252797913786164703145518004581268260662702701532760367047271251099250139623865694578922711908781442019855402220475887684331597897586217918381518426369 (-550863043618666474467/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_13 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2279128297613375786123678431290543704249171164144712511680787554165274407641959622751889642048643634129145017521012713864064647773521935024892667723557226115311637525879458428830515718858191312539563846362863816519095094137832699066427614162424066 (-1102702387946190793869/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_14 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2597780152739779156772269868542342003815248247567971288895967129440112821138345486747495647634144247585948006063022236350700051392526996904347003103960992627300393662463658605163309612744440491138546890991722308982223390841982565150294191521739010 (-1095288802379880633837/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_15 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1770322591150026354089208061137752435359108910490291391152408857548872089154967331840325562239966770273730573383692029120047277384015364253129539892087404946941445895084605233013438649743254651007113457341072998732824294475778543934215645554950402 (-275211053255493907071/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_16 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1558431898357560183243439044973843022496320011176963921853456939969392067198382810880680086697438998076538499094418882361411121474346611283118870555059672929129137223303659141529467999881629245873832793019955749080843881285479259346788619680997634 (-1101650243349229463319/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_17 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1626551265879673758091849143509843662135236572192499401870935527909996747586836916241921168410119974829076909165745706320317247801922709250278820629050575910044822820486983504327244119547095420254774607932012758060216898093232331848778405235884289 (-275018451601774440363/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_18 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1435733686637343381226115332812120712260896444570587701597169401159896403064367079748980160465347350897941624085514879502696736831085071352494590997762535040875035844141123086706706722631060085099681634311587187517498641875584182031163976954028289 (-1101616086597209106309/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_19 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1142724384279726625357075791481713272527904796148502099261823082097296674539034097584778651674213505035541103932282229210872053424207276911036948251703988268028451618411705694964244080015201343385993031780855321516251201103905927506033148367577345 (-438944820945527363859/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_20 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1242781222758442367879856537151408676234060965169979212738735162930864493677670566540003732773046038852313577878342882736535041448603617765901019258754918684376372649739009041107277740704678136084845105508767982175235705220838744756017407384039681 (-1093915315871791720689/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_21 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2486691344851177671129138878771475656368498926517706032848460401923754344741259415482821007697612379798381084942577140200285298678485538047390386203438066622684508963373630643308605100163150877895285518551203853405231642047481713229581877059424385 (-21814561149947223/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_22 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 894727461257402041480685815218133460241825157668826182411825890122530444706703358126404151817113518973484185654194021140159375687974499179436500025918692297883909619726739527246464299462876718606384043546592247699156724942850735757591569941827846 (-43807128739030611/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_23 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2702597380491081023657486004103951098664417611556614121203662881107730882034864921950413358700099871273793710783523091588435141924802314355076696512442500064520863340012783056413726851518283478697674123803884202342415637759654624328059359124193538 (-8705199481445961/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_24 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 2036778453501621922745957061054199519306223534010611221256287900241531821264748161480287556119679844123631683922259516282166429038763354251771707892691150674876911796664641813145310213508087586077837708463572393977284802463065374346182857710747906 (-1097119224048210333669/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_25 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1416576976063375897743743846431080320791127888628871570865053014429774339119177943886889683610742984659549667741731872379130588959692913732381333314506139207877145654148394524380529478504022592648798005697594650415319797109810712843024368475242754 (-1091942071410014803797/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_26 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 953798176912509869170571558324143634963073235819359306698948460600657180152131443307081666583545600588115185371234200054013284672397859054519764559526925210093734634998209761889212063390284125839598168474788832584959548803038146328592894653276418 (-137864325132887107077/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_27 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 1971379661915053844731453470811955843204649100295901025240595111331759987341210478644177604882929837418004029502961327369223630328146083698093380453358137959979931234122791606253993755326400202079624129169793991435927498869379008252169819835007234 (-1093478445061373671077/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p46_6_28 : ReplayLeaf 126 7 := (decodeReplayLeaf 16 779797147741382982975999406645666209340339622603053523618212670176266759576810316692805939804481466871842858460476236182172976768775411366832796240527223680345580419730483246465433728955565068663798225079335684288782129095019123711936482080215298 (-549935659672678371537/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p46_6 : ChartTree 126 7 :=
  .split 0 false
    (.split 2 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_0)
      (.split 2 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_1)
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_2)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_3)))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_5))))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_7))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_9)))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_10)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_12)))
          (.split 1 false
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_13)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_14))
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_15)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_16))))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_17)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_18)
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_19)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_20))))
          (.split 1 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_21)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_22))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_23)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_24)))
            (.split 1 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_25)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_26))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_27)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p46_6_28)))))))

private theorem support_Hlawka330_advB2Span2Cap64p46_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p46_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_0.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_1.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_2.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_3_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_3.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_4_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_4.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_5_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_5.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_6_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_6.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_7_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_7.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_8_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_8.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_9_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_9.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_10_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_10.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_11_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_11.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_12_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_12.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_13_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_13.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_14_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_14.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_15_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_15.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_16_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_16.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p46_6_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_17_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_17.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_18_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_18.Valid model_Hlawka330_advB2Span2Cap64p46_6 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p46_6_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_19_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_19.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_20_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_20.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p46_6_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_21_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_21.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_22_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_22.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p46_6_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_23_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_23.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_24_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_24.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p46_6_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_25_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_25.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_26_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_26.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p46_6_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_27_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_27.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p46_6_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p46_6_28_valid : leaf_Hlawka330_advB2Span2Cap64p46_6_28.Valid model_Hlawka330_advB2Span2Cap64p46_6 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p46_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p46_6_28 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p46_6 : tree_Hlawka330_advB2Span2Cap64p46_6.Valid model_Hlawka330_advB2Span2Cap64p46_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_2_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_4_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_5_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_6_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_7_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_8_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_9_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_10_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_11_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_12_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_13_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_14_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_15_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_16_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_17_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_18_valid,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_19_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_20_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_21_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_22_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_23_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_24_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p46_6_25_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_26_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p46_6_27_valid,leaf_Hlawka330_advB2Span2Cap64p46_6_28_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p46_6.orders model_Hlawka330_advB2Span2Cap64p46_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p46_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p46_6.orders model_Hlawka330_advB2Span2Cap64p46_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p46_6.orders model_Hlawka330_advB2Span2Cap64p46_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p46_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p46_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p46_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p46_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p46_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p46_6.signs i (model_Hlawka330_advB2Span2Cap64p46_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p46_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p46_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p46_6 valid_Hlawka330_advB2Span2Cap64p46_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![true,true,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p46_6 p ha hb X h

#print axioms solution
