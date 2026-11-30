-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:06:08.680273+00:00
-- url     : https://prove2.me/submissions/ec87b51b-6e31-4cbe-a3b9-766427a8644d

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p20_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_0_valid : cap_Hlawka330_advB3Span2Cap64p20_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_1_valid : cap_Hlawka330_advB3Span2Cap64p20_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_2_valid : cap_Hlawka330_advB3Span2Cap64p20_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_3_valid : cap_Hlawka330_advB3Span2Cap64p20_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_4_valid : cap_Hlawka330_advB3Span2Cap64p20_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_5_valid : cap_Hlawka330_advB3Span2Cap64p20_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_6_valid : cap_Hlawka330_advB3Span2Cap64p20_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p20_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p20_0_7_valid : cap_Hlawka330_advB3Span2Cap64p20_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p20_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p20_0 : ChartReplay 64 58 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7794749713446358455594307275159421120342211052058904480470331406369602903771248900399186140474738687512416092947075636443071799237676232966050987106225019065290978101967918182888029207406212237426597042366619453693709704297464005232580139644756592882580298773755961899211341404461917628675768007417525093702439886474557405227244128420125979819523133553764139090708144921503070515290997899854741026765118963948494816279796550115517075705970422472518004204296579669349344006528101595717715292480438865185790713103063945145618538208231527499883919640640420652380362276121080242913766178848363437336742462358103382611257408313047904872484364098516804175822222620760142615929543304450480288389237371498247486035595505584094374393621745141078153240904018777495963059624172208730479639954412633710979739888599804314808178521288520468774700836771035373792993966655326823705632442769335398056926385276915395187881178233776021502963747491914046447682268776191142652250198732683168771103912618540308557942199524524605620775295252086489885353201851453249789727961235974370429301559706378373696241610660398706883564980072103215870414243975545944211211049411775316607847004608337707444509919460413528464397039239164571445127859652579461475647522383811557658032709576946521754690707426976961696511429247670007153689681957185888635790299041331967153413032024779906136738907552358377859881619710942189363154437389560453629118403311553827296577395252141917266687626812927998544120708458672904513096279909031569260150449 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p20_0_0,cap_Hlawka330_advB3Span2Cap64p20_0_1,cap_Hlawka330_advB3Span2Cap64p20_0_2,cap_Hlawka330_advB3Span2Cap64p20_0_3,cap_Hlawka330_advB3Span2Cap64p20_0_4,cap_Hlawka330_advB3Span2Cap64p20_0_5,cap_Hlawka330_advB3Span2Cap64p20_0_6,cap_Hlawka330_advB3Span2Cap64p20_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_0_0 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2271183983542952014532766032537000351161281173363237698713252299640869916862884223964565914660953371688776891099999368456467800141502097823845695491278787306041926383579924709975106291483515122855978377949023677012476803445735688260002836998537349 (-56393244286054555839/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_1 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2386657349531280830878549688703277192171045226680605700492405830370968615640361882621531503722061453542061921525151432699095725146022684600685560079511305888879725926666838194045150026889829645222003675846135289593028692550489104348605153546682498 (-223972926630765898377/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_2 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1679278694195397024764597693367681363217858314000237610692914685155519698906537599879889179532370394384163409377951281241953356365363616060421391431265133393784135965163948453366113595878291250755633857175714142056611808860599634443049062492586498 (-7027131187202097573/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_3 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2544511208720699065623472778301447646823677993480467602146073916248761877532769069152366780638818764098054852895228630155258604142277928491578717589961646769461865890661281728468993148591971814406354432261455907501919156349746867679296208508784770 (-2207701856094902412717/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_4 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1957887507742611617752884329089165600517068535665138593120187039495864936430091355290705294190000666201712163597417829446065743481136846690202252766164347604906471264895898540760519838883791480765749983936930316734296584777962926420495230798966913 (-2248488542388909431709/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_5 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1766746686081874878801262534910472233093310409519650420483879743088774006949102335108103859718824485051664527802678833847930768234834598387898111453162888926998403144546387054482661141832135697031210261286364108457524406656695597959891852992016642 (-2245725963424860562539/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_6 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1301229781410645116094765737643751838977779223844861382527838643549618260090171554772868061753997508196477220993448378024415185430614725733217556935369293408067616384603408191075590120688267486255988082676764806507689294348829652599886260041982214 (-1123215933496864732911/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_7 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1279651227157109919597240555155821777746526068481504875067681054186727139451572158977528350280291199782166179434290374741101186450542728523464449517774488583254989394961030897641314846997819643513160454169318074758069972835823378354342140711940614 (-281903731555020088227/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_8 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2554734108348107466166551203061242045476296060898249840291146520526967172341794698791896263429787357817645483655559559891928430813592346783655458911311627741301521451843245379908903414779827540478538712991434745195972939600603293147794644077953154 (-1105066180643188479261/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_9 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 2497527988322656862125218979631509067438820045903780838206653277448045903649105974109734078938849127046643946968802391329030355408821398005565211879207610581496673526615902700276510342780285274105834935631841991602258916154129934798150814768763009 (-2240872363319929989069/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_10 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1146043753120731859936629316185816935010852540996983682411091164688889377543746035921254064691938645569192409512386764881949100429930785677104602816580897684528650488370035081634647355230823054460862176329040858208133499117513863455155043620905090 (-2252774387440645308873/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_11 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1514980928370679008987003779615132779600858561474698458920044685087408739738939355637855737830656462186894212740637371012975836442901983747036247332230109655066756545100190977175367836564949198757273616379188554331027561392488560406498806364528903 (-225212863854825308049/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_12 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 3435557430400874709226864242753056609108063758753999221480019160275446912178069199877785437761865517403971995073854733793097677149050604588084781643482003335647679061353628230573087991113488195660675988209533761935515974622022136922531821961277570 (-221363857111462685457/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_13 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 1699155836844362080494938211802550248527887591155084167406227965806801777819831951576577498043333662376020633668732752050831726205352811296551432850400452071323288187651930805244600974110997858330653440597680607574987813375232171167481824557977729 (-1112419413148357596531/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_14 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 731339202182556683836100250488880516852306841698286665149573017202208778600201366555178694494064623187855969207265507092277097630778729684318376710586385166080379295404693201310302774837157097965707346313062188171180338355067768950836970770272386 (-226104613315719339951/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_0_15 : ReplayLeaf 58 8 := (decodeReplayLeaf 16 679163473920360460259096941772567856095808919848263028402901732862767412601375920761388923024993364887675578244676570769660269506427180261695289003951306824269518004767331641213929829079959581851972168986524702756412634829368038711496618092245255 (-224314675717675070343/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_0 : ChartTree 58 8 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_0)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_1))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_3))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_4)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_6)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_7)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_8)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_9)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_10))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_11)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_12)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p20_0_15)))))

private theorem support_Hlawka330_advB3Span2Cap64p20_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_0.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p20_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_1.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p20_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_2.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p20_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_3.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p20_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_4.Valid model_Hlawka330_advB3Span2Cap64p20_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p20_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_5.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p20_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_6.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p20_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_7.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p20_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_8.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p20_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_9.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p20_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_10.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p20_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_11.Valid model_Hlawka330_advB3Span2Cap64p20_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p20_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_12.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p20_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_13.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p20_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_14.Valid model_Hlawka330_advB3Span2Cap64p20_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p20_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p20_0_15.Valid model_Hlawka330_advB3Span2Cap64p20_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p20_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_0 : tree_Hlawka330_advB3Span2Cap64p20_0.Valid model_Hlawka330_advB3Span2Cap64p20_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p20_0_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p20_0_3_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p20_0_6_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p20_0_7_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_8_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p20_0_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p20_0_11_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p20_0_12_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p20_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p20_0_15_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_0.orders model_Hlawka330_advB3Span2Cap64p20_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_0.orders model_Hlawka330_advB3Span2Cap64p20_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_0.orders model_Hlawka330_advB3Span2Cap64p20_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p20_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_0.signs i (model_Hlawka330_advB3Span2Cap64p20_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_0 valid_Hlawka330_advB3Span2Cap64p20_0

private def model_Hlawka330_advB3Span2Cap64p20_1 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 153571839285090901547624216330567027658208062740662684908362059971211484647550712038709442403452853522077472788311185583703635380435658400435558925791889040759081528723940099994839141662921903022947620593517562044417 (-1047321460250290587141/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_1_0

private theorem support_Hlawka330_advB3Span2Cap64p20_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_1_0.Valid model_Hlawka330_advB3Span2Cap64p20_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_1 : tree_Hlawka330_advB3Span2Cap64p20_1.Valid model_Hlawka330_advB3Span2Cap64p20_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_1.orders model_Hlawka330_advB3Span2Cap64p20_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_1.orders model_Hlawka330_advB3Span2Cap64p20_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_1.orders model_Hlawka330_advB3Span2Cap64p20_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_1.signs i (model_Hlawka330_advB3Span2Cap64p20_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_1 valid_Hlawka330_advB3Span2Cap64p20_1

private def model_Hlawka330_advB3Span2Cap64p20_2 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 153571839285090901547624216330567027658208062740662684908362059971211484647550712038709442403452853522077472788311185583703635291397846261579128005284034627372426216630046319456252597283942603531171598166015040430081 (-1047321460250290587141/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_2_0

private theorem support_Hlawka330_advB3Span2Cap64p20_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_2_0.Valid model_Hlawka330_advB3Span2Cap64p20_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_2 : tree_Hlawka330_advB3Span2Cap64p20_2.Valid model_Hlawka330_advB3Span2Cap64p20_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_2.orders model_Hlawka330_advB3Span2Cap64p20_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_2.orders model_Hlawka330_advB3Span2Cap64p20_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_2.orders model_Hlawka330_advB3Span2Cap64p20_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_2.signs i (model_Hlawka330_advB3Span2Cap64p20_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_2 valid_Hlawka330_advB3Span2Cap64p20_2

private def model_Hlawka330_advB3Span2Cap64p20_3 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 127421299510975236144220662334342888631272198898102651717037345863337824055873528205454327838616891154530462436537356159112011123111017361861893396133224092 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3698900970968991491603473604759426865756044984015236325714468593366972572276162544139814578590873238915175801822418014372626006693193219524062493182119037254634906703451287610052055368263760825659498083606746896376411096386747928768567954471575586 (-266267049969611979381/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_3 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_3_0

private theorem support_Hlawka330_advB3Span2Cap64p20_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_3_0.Valid model_Hlawka330_advB3Span2Cap64p20_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_3 : tree_Hlawka330_advB3Span2Cap64p20_3.Valid model_Hlawka330_advB3Span2Cap64p20_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_3.orders model_Hlawka330_advB3Span2Cap64p20_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_3.orders model_Hlawka330_advB3Span2Cap64p20_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_3.orders model_Hlawka330_advB3Span2Cap64p20_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_3.signs i (model_Hlawka330_advB3Span2Cap64p20_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_3 valid_Hlawka330_advB3Span2Cap64p20_3

private def model_Hlawka330_advB3Span2Cap64p20_4 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1646881696590489086691702624967501696266295864820181449252550835590692105369682315923138600146164391825399813586571655935989292700 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_4_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3646036119043315975612161232774779155177602153454267479627231134949827582685096527280750322699244910697451680563575889984894885227824860479324791384285872111377778757327055043636772478528058234458174623519277666231186041652547648936113572883025954 (-524923106158513691811/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_4 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_4_0

private theorem support_Hlawka330_advB3Span2Cap64p20_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_4_0.Valid model_Hlawka330_advB3Span2Cap64p20_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_4 : tree_Hlawka330_advB3Span2Cap64p20_4.Valid model_Hlawka330_advB3Span2Cap64p20_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_4.orders model_Hlawka330_advB3Span2Cap64p20_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_4.orders model_Hlawka330_advB3Span2Cap64p20_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_4.orders model_Hlawka330_advB3Span2Cap64p20_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_4.signs i (model_Hlawka330_advB3Span2Cap64p20_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_4 valid_Hlawka330_advB3Span2Cap64p20_4

private def model_Hlawka330_advB3Span2Cap64p20_5 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1732930577309335971338100107258995807309258361406640552582326958286420273286409591333844660539499590128224290079534281625206654257 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_5_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3063119417339008658864994754541328030209607810334459466014624841345818202802851147941058526567842970669895214851941333596812850254299218328647961078896150542550162849414291787580965970986316101848717202448890335806715405399785184141668650463346688 (-1128692001181884429/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_5 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_5_0

private theorem support_Hlawka330_advB3Span2Cap64p20_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_5_0.Valid model_Hlawka330_advB3Span2Cap64p20_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_5 : tree_Hlawka330_advB3Span2Cap64p20_5.Valid model_Hlawka330_advB3Span2Cap64p20_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_5.orders model_Hlawka330_advB3Span2Cap64p20_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_5.orders model_Hlawka330_advB3Span2Cap64p20_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_5.orders model_Hlawka330_advB3Span2Cap64p20_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_5.signs i (model_Hlawka330_advB3Span2Cap64p20_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_5 valid_Hlawka330_advB3Span2Cap64p20_5

private def model_Hlawka330_advB3Span2Cap64p20_6 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 217050014631095265176474307408081558385759056347110897406130777434661555737072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_6_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3637065060984886295433836757384499096298636646298232447079644719472749126865091159984773357726833426200403982846060020965696107999555950102338771789039590943582986516379277409019272176408873727663298166187002658555954396719076416493089538840723490 (-530288894040704937/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_6 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_6_0

private theorem support_Hlawka330_advB3Span2Cap64p20_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_6_0.Valid model_Hlawka330_advB3Span2Cap64p20_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_6 : tree_Hlawka330_advB3Span2Cap64p20_6.Valid model_Hlawka330_advB3Span2Cap64p20_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_6.orders model_Hlawka330_advB3Span2Cap64p20_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_6.orders model_Hlawka330_advB3Span2Cap64p20_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_6.orders model_Hlawka330_advB3Span2Cap64p20_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_6.signs i (model_Hlawka330_advB3Span2Cap64p20_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_6 valid_Hlawka330_advB3Span2Cap64p20_6

private def model_Hlawka330_advB3Span2Cap64p20_7 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 21226485790843666693107887194071050839114525528362868620500121823133606233607800730784312109708890347391 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_7_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3832791575149453652854099518513939543972460333936623099808097185882691546018081053779738366157833616370285095131586314542769260685019153519018964477095317026065290607120058203156939786675155377281737068698550894980854186066063325163715291981656098 (-551810438106210057/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_7 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_7_0

private theorem support_Hlawka330_advB3Span2Cap64p20_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_7_0.Valid model_Hlawka330_advB3Span2Cap64p20_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_7 : tree_Hlawka330_advB3Span2Cap64p20_7.Valid model_Hlawka330_advB3Span2Cap64p20_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_7.orders model_Hlawka330_advB3Span2Cap64p20_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_7.orders model_Hlawka330_advB3Span2Cap64p20_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_7.orders model_Hlawka330_advB3Span2Cap64p20_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_7.signs i (model_Hlawka330_advB3Span2Cap64p20_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_7 valid_Hlawka330_advB3Span2Cap64p20_7
private def model_Hlawka330_advB3Span2Cap64p20_8 : ChartReplay 64 15 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 14168556150130560839027993943033863254798263928232773697553040918777270504854385471642807031216590019932994275598068262659710005780142858617947420550647739543756599788917916863544249165065710382346352848670151353604164005974835705868491506932793953245597402927582861061634516743688741597595822988482127870082922175778588254155486948968046147718463224321233869242846950547297207612041980420 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p20_0_0,cap_Hlawka330_advB3Span2Cap64p20_0_4,cap_Hlawka330_advB3Span2Cap64p20_0_2,cap_Hlawka330_advB3Span2Cap64p20_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_8_0 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3728009562849375966075436596912015937839394259883784540907473701007163132749047769929886824770667630676855600205343985365233024638871710987195874176568036851445187195348071194004798379982181467875831997204945789477381859878681223170117232011837569 (-1077951873425945841/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_8_1 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3826417187774003341285435094270311287601305287134221669980960955379398879298880804477406426085561328641683280759932838713288494175100633025455190183008431725334663204414859359675891869780208219423564270795547122936694463614648161660491577777172610 (-2203570844834645361/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_8_2 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 2974980326265564851649089365858921031272174465472101800977632884107101449883051319745013022871929594841891914893413016277702098595649818675431732095330402075992360900450396632468744225029724583353926623283596283080946599006825430005906676242940033 (-1123463890521959817/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_8 : ChartTree 15 4 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p20_8_0)
    (.split 2 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_8_1)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_8_2))

private theorem support_Hlawka330_advB3Span2Cap64p20_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_8_0.Valid model_Hlawka330_advB3Span2Cap64p20_8 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_8) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p20_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p20_8_1.Valid model_Hlawka330_advB3Span2Cap64p20_8 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p20_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p20_8_2.Valid model_Hlawka330_advB3Span2Cap64p20_8 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p20_8_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_8 : tree_Hlawka330_advB3Span2Cap64p20_8.Valid model_Hlawka330_advB3Span2Cap64p20_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p20_8_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_8_1_valid,leaf_Hlawka330_advB3Span2Cap64p20_8_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_8.orders model_Hlawka330_advB3Span2Cap64p20_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_8.orders model_Hlawka330_advB3Span2Cap64p20_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_8.orders model_Hlawka330_advB3Span2Cap64p20_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p20_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_8.signs i (model_Hlawka330_advB3Span2Cap64p20_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_8 valid_Hlawka330_advB3Span2Cap64p20_8

private def model_Hlawka330_advB3Span2Cap64p20_9 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 124413387605332138076854017607752024541034222385897291174051247582872041420144255302092613740011304734024117914745900524969039599882979950922303060451171996 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_9_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3649149482704049153673562090277955549504974583586934931518881265918449249668225256932472132634663606890779107976611192744773382234149175548658184815623200089834258270156260044411863182146776986630533410558454902282150969124910574462244368181100578 (-5253713325905893899/1250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_9 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_9_0

private theorem support_Hlawka330_advB3Span2Cap64p20_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_9_0.Valid model_Hlawka330_advB3Span2Cap64p20_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_9 : tree_Hlawka330_advB3Span2Cap64p20_9.Valid model_Hlawka330_advB3Span2Cap64p20_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_9.orders model_Hlawka330_advB3Span2Cap64p20_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_9.orders model_Hlawka330_advB3Span2Cap64p20_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_9.orders model_Hlawka330_advB3Span2Cap64p20_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_9.signs i (model_Hlawka330_advB3Span2Cap64p20_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_9 valid_Hlawka330_advB3Span2Cap64p20_9

private def model_Hlawka330_advB3Span2Cap64p20_10 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 122986038262650488911185371960012664835725528442822255652951559735717917257136778814550234550840169114766725462837831611526517276848475990228949785612295836 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_10_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3635618674885441544995396802246073563382020315653762909787156849979920443476935815639558481174900581130094374707796462406817996005381994705306678584994521540952280144996195252208934933565964463097952692803723417577765143860694516754740441324191778 (-523423294758961083/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_10 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_10_0

private theorem support_Hlawka330_advB3Span2Cap64p20_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_10_0.Valid model_Hlawka330_advB3Span2Cap64p20_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_10 : tree_Hlawka330_advB3Span2Cap64p20_10.Valid model_Hlawka330_advB3Span2Cap64p20_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_10.orders model_Hlawka330_advB3Span2Cap64p20_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_10.orders model_Hlawka330_advB3Span2Cap64p20_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_10.orders model_Hlawka330_advB3Span2Cap64p20_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_10.signs i (model_Hlawka330_advB3Span2Cap64p20_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_10 valid_Hlawka330_advB3Span2Cap64p20_10

private def model_Hlawka330_advB3Span2Cap64p20_11 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_11_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2067657116697690516462704728895323714650931414837518132355752542903035003140906050128347996777333489025615695337461621614251234704264989869464229769639646918802372499928770588549674336927590526305356789355293102987593199425054295909764080673550336 (-97388962821373622961/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_11 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_11_0

private theorem support_Hlawka330_advB3Span2Cap64p20_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_11_0.Valid model_Hlawka330_advB3Span2Cap64p20_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_11 : tree_Hlawka330_advB3Span2Cap64p20_11.Valid model_Hlawka330_advB3Span2Cap64p20_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_11.orders model_Hlawka330_advB3Span2Cap64p20_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_11.orders model_Hlawka330_advB3Span2Cap64p20_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_11.orders model_Hlawka330_advB3Span2Cap64p20_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_11.signs i (model_Hlawka330_advB3Span2Cap64p20_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_11 valid_Hlawka330_advB3Span2Cap64p20_11

private def model_Hlawka330_advB3Span2Cap64p20_12 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 304537773116915786516289693142733482896624360613116000709304400081566554338436445786008412317072304437900397188091051335732886040723292052715402791373775535264657865531985503798450671824830901431273664882408280496013200315582083072 (-182978580858530433663/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_12 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_12_0

private theorem support_Hlawka330_advB3Span2Cap64p20_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_12_0.Valid model_Hlawka330_advB3Span2Cap64p20_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_12 : tree_Hlawka330_advB3Span2Cap64p20_12.Valid model_Hlawka330_advB3Span2Cap64p20_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_12.orders model_Hlawka330_advB3Span2Cap64p20_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_12.orders model_Hlawka330_advB3Span2Cap64p20_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_12.orders model_Hlawka330_advB3Span2Cap64p20_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_12.signs i (model_Hlawka330_advB3Span2Cap64p20_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_12 valid_Hlawka330_advB3Span2Cap64p20_12

private def model_Hlawka330_advB3Span2Cap64p20_13 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 31132911309546403228903356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_13_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 14406806616713274382454649121577949397046750831565551006746719290116226351145308834409952138167571755277412162211507285442587553461147180171419687043702487172475119676501375346795896832 (-1046035273236065760927/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_13 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_13_0

private theorem support_Hlawka330_advB3Span2Cap64p20_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_13_0.Valid model_Hlawka330_advB3Span2Cap64p20_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_13 : tree_Hlawka330_advB3Span2Cap64p20_13.Valid model_Hlawka330_advB3Span2Cap64p20_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_13.orders model_Hlawka330_advB3Span2Cap64p20_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_13.orders model_Hlawka330_advB3Span2Cap64p20_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_13.orders model_Hlawka330_advB3Span2Cap64p20_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_13.signs i (model_Hlawka330_advB3Span2Cap64p20_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_13 valid_Hlawka330_advB3Span2Cap64p20_13

private def model_Hlawka330_advB3Span2Cap64p20_14 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_14_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1538351485456119226872579168028233017978139617971894338488130297316663350131692938275596986636727522043572412332041884241623014185224935671996265320456059837744932135192139743185720114087621772359920059222754088916927366116604784555344756040695808 (-108818423063766228441/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_14 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_14_0

private theorem support_Hlawka330_advB3Span2Cap64p20_14 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_14.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_14_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_14_0.Valid model_Hlawka330_advB3Span2Cap64p20_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_14 : tree_Hlawka330_advB3Span2Cap64p20_14.Valid model_Hlawka330_advB3Span2Cap64p20_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_14 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_14.orders model_Hlawka330_advB3Span2Cap64p20_14.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_14.orders model_Hlawka330_advB3Span2Cap64p20_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_14.orders model_Hlawka330_advB3Span2Cap64p20_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_14.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_14.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_14.signs i (model_Hlawka330_advB3Span2Cap64p20_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_14 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_14 valid_Hlawka330_advB3Span2Cap64p20_14

private def model_Hlawka330_advB3Span2Cap64p20_15 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 175610103500405172698474525158787187722595928536018157306200629451153997449720 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 541258672957441363153928555148926816799459057606587498124582516590318015038926202115365205974214923357909606703493359257116742840100937708110069310315486620178513649817563932859969242738632466910859824398219605531789899636651613062681963380486144 (-1091931471121272075363/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_15 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_15_0

private theorem support_Hlawka330_advB3Span2Cap64p20_15 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_15.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_15_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_15_0.Valid model_Hlawka330_advB3Span2Cap64p20_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_15 : tree_Hlawka330_advB3Span2Cap64p20_15.Valid model_Hlawka330_advB3Span2Cap64p20_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_15 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_15.orders model_Hlawka330_advB3Span2Cap64p20_15.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_15.orders model_Hlawka330_advB3Span2Cap64p20_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_15.orders model_Hlawka330_advB3Span2Cap64p20_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_15.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_15.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_15.signs i (model_Hlawka330_advB3Span2Cap64p20_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_15 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_15 valid_Hlawka330_advB3Span2Cap64p20_15

private def model_Hlawka330_advB3Span2Cap64p20_16 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_16_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3534969630253380875823524528178937094044347000500494088663884080093929851145616161079056281656891838661767751284327585806361899725317841947074690363373186675222853547842957148129280000 (-921900395623146537/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_16 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_16_0

private theorem support_Hlawka330_advB3Span2Cap64p20_16 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_16.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_16_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_16_0.Valid model_Hlawka330_advB3Span2Cap64p20_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_16 : tree_Hlawka330_advB3Span2Cap64p20_16.Valid model_Hlawka330_advB3Span2Cap64p20_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_16 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_16.orders model_Hlawka330_advB3Span2Cap64p20_16.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_16.orders model_Hlawka330_advB3Span2Cap64p20_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_16.orders model_Hlawka330_advB3Span2Cap64p20_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_16.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_16.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_16.signs i (model_Hlawka330_advB3Span2Cap64p20_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_16 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_16 valid_Hlawka330_advB3Span2Cap64p20_16

private def model_Hlawka330_advB3Span2Cap64p20_17 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_17_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29334082784768682719356073327375017996389446829380116872632969586312663633627248149552298808826825613412141342114699599104807515350527952231053490093531647512649983092399332632432578618416338312318976 (-1025741149952676537/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_17 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_17_0

private theorem support_Hlawka330_advB3Span2Cap64p20_17 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_17.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_17_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_17_0.Valid model_Hlawka330_advB3Span2Cap64p20_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_17 : tree_Hlawka330_advB3Span2Cap64p20_17.Valid model_Hlawka330_advB3Span2Cap64p20_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_17 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_17.orders model_Hlawka330_advB3Span2Cap64p20_17.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_17.orders model_Hlawka330_advB3Span2Cap64p20_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_17.orders model_Hlawka330_advB3Span2Cap64p20_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_17.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_17.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_17.signs i (model_Hlawka330_advB3Span2Cap64p20_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_17 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_17 valid_Hlawka330_advB3Span2Cap64p20_17

private def model_Hlawka330_advB3Span2Cap64p20_18 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 28903603811854431625942704 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_18_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3562666768090823805636456817313020201372837383565933308465403994942938596313247126377289908128696189609376954593830021868543365855116537390061153723147040537853255142422944416474594771304898779361956106602871247374627521791706282746314363857633314 (-102584066021191541967/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_18 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_18_0

private theorem support_Hlawka330_advB3Span2Cap64p20_18 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_18.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_18_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_18_0.Valid model_Hlawka330_advB3Span2Cap64p20_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_18 : tree_Hlawka330_advB3Span2Cap64p20_18.Valid model_Hlawka330_advB3Span2Cap64p20_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_18 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_18.orders model_Hlawka330_advB3Span2Cap64p20_18.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_18.orders model_Hlawka330_advB3Span2Cap64p20_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_18.orders model_Hlawka330_advB3Span2Cap64p20_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_18.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_18.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_18.signs i (model_Hlawka330_advB3Span2Cap64p20_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_18 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_18 valid_Hlawka330_advB3Span2Cap64p20_18

private def model_Hlawka330_advB3Span2Cap64p20_19 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 769259311747293061258130936718853914009138315244351582089685621106562264202837750546092232832552461111468400318243880633853707413677338426996677756793731357840529374571888218875362340825260918061394796375213122566894734355130368034 (-498777954863575859091/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_19_0

private theorem support_Hlawka330_advB3Span2Cap64p20_19 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_19.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_19_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_19_0.Valid model_Hlawka330_advB3Span2Cap64p20_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_19 : tree_Hlawka330_advB3Span2Cap64p20_19.Valid model_Hlawka330_advB3Span2Cap64p20_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_19 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_19.orders model_Hlawka330_advB3Span2Cap64p20_19.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_19.orders model_Hlawka330_advB3Span2Cap64p20_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_19.orders model_Hlawka330_advB3Span2Cap64p20_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_19.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_19.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_19.signs i (model_Hlawka330_advB3Span2Cap64p20_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_19 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_19 valid_Hlawka330_advB3Span2Cap64p20_19

private def model_Hlawka330_advB3Span2Cap64p20_20 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2230074524429507164150905969885475178744450743980604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2688788104929106663645259889022390891019830018464778871625491433107519994404897173159526060652133641668092533825794481300698161665619121804696846695419287877426233428239027710683307183831368746713433999813512631266828663226874319011094995052572672 (-1128482663764433064063/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_20 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_20_0

private theorem support_Hlawka330_advB3Span2Cap64p20_20 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_20.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_20_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_20_0.Valid model_Hlawka330_advB3Span2Cap64p20_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_20 : tree_Hlawka330_advB3Span2Cap64p20_20.Valid model_Hlawka330_advB3Span2Cap64p20_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_20 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_20.orders model_Hlawka330_advB3Span2Cap64p20_20.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_20.orders model_Hlawka330_advB3Span2Cap64p20_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_20.orders model_Hlawka330_advB3Span2Cap64p20_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_20.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_20.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_20.signs i (model_Hlawka330_advB3Span2Cap64p20_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_20 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_20 valid_Hlawka330_advB3Span2Cap64p20_20

private def model_Hlawka330_advB3Span2Cap64p20_21 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_21_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 145605789820867598305176258558892919622271573709405165620072871118101430723723851447297286760209021525361149583050300186724710342566385222918901114828919031941757588700636680111272724818973578260121526005245713223680 (-1071988804397290011/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_21 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_21_0

private theorem support_Hlawka330_advB3Span2Cap64p20_21 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_21.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_21_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_21_0.Valid model_Hlawka330_advB3Span2Cap64p20_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_21 : tree_Hlawka330_advB3Span2Cap64p20_21.Valid model_Hlawka330_advB3Span2Cap64p20_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_21 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_21.orders model_Hlawka330_advB3Span2Cap64p20_21.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_21.orders model_Hlawka330_advB3Span2Cap64p20_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_21.orders model_Hlawka330_advB3Span2Cap64p20_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_21.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_21.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_21.signs i (model_Hlawka330_advB3Span2Cap64p20_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_21 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_21 valid_Hlawka330_advB3Span2Cap64p20_21

private def model_Hlawka330_advB3Span2Cap64p20_22 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 37976105416368781363829184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_22_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3267843713713600956666609833826755060968707655192441344609000123213478361808705835313192577498108324609887707251328283712224311406960904302087692613876670981388928893116915323213532868319996822020557284966208207745011675167429405891724568303992866 (-69516153655865248239/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_22 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_22_0

private theorem support_Hlawka330_advB3Span2Cap64p20_22 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_22.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_22_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_22_0.Valid model_Hlawka330_advB3Span2Cap64p20_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_22 : tree_Hlawka330_advB3Span2Cap64p20_22.Valid model_Hlawka330_advB3Span2Cap64p20_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_22 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_22.orders model_Hlawka330_advB3Span2Cap64p20_22.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_22.orders model_Hlawka330_advB3Span2Cap64p20_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_22.orders model_Hlawka330_advB3Span2Cap64p20_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_22.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_22.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_22.signs i (model_Hlawka330_advB3Span2Cap64p20_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_22 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_22 valid_Hlawka330_advB3Span2Cap64p20_22

private def model_Hlawka330_advB3Span2Cap64p20_23 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 93821308963230909248604891756270575853081825636692854594915399471914534117120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_23_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2727019999181826984246688812706166359204900745133151426763360894494995710658184913361413956941449146140391341050493427723514541430419479107134361438574528606362801445515645375759710445093950666153831849103983029802776319047848759469602380508729344 (-110643432581960868843/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_23 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_23_0

private theorem support_Hlawka330_advB3Span2Cap64p20_23 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_23.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_23_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_23_0.Valid model_Hlawka330_advB3Span2Cap64p20_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_23 : tree_Hlawka330_advB3Span2Cap64p20_23.Valid model_Hlawka330_advB3Span2Cap64p20_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_23 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_23.orders model_Hlawka330_advB3Span2Cap64p20_23.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_23.orders model_Hlawka330_advB3Span2Cap64p20_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_23.orders model_Hlawka330_advB3Span2Cap64p20_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_23.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_23.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_23.signs i (model_Hlawka330_advB3Span2Cap64p20_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_23 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_23 valid_Hlawka330_advB3Span2Cap64p20_23

private def model_Hlawka330_advB3Span2Cap64p20_24 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 766983900771101077041500543490164288643738434693840179280742811563027555102350732599714015601416377770718612023138781148686342817891506056921783964721008421804905191508915605915300533373791783826066301806089128693793177164887986210 (-49730261197202041209/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_24 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_24_0

private theorem support_Hlawka330_advB3Span2Cap64p20_24 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_24.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_24_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_24_0.Valid model_Hlawka330_advB3Span2Cap64p20_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_24) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_24_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_24 : tree_Hlawka330_advB3Span2Cap64p20_24.Valid model_Hlawka330_advB3Span2Cap64p20_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_24_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_24 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_24.orders model_Hlawka330_advB3Span2Cap64p20_24.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_24.orders model_Hlawka330_advB3Span2Cap64p20_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_24.orders model_Hlawka330_advB3Span2Cap64p20_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_24.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_24.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_24.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_24.signs i (model_Hlawka330_advB3Span2Cap64p20_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_24 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_24 valid_Hlawka330_advB3Span2Cap64p20_24

private def model_Hlawka330_advB3Span2Cap64p20_25 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_25_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 803324630325184652647353374516826026175854173585873005621744681614535999550882713595864861986449628781634577367492643701605609780539597005791794390049751283736901744038804579282288309904226470939610080527241576365938382724303523874 (-208346186897636391129/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_25 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_25_0

private theorem support_Hlawka330_advB3Span2Cap64p20_25 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_25.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_25_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_25_0.Valid model_Hlawka330_advB3Span2Cap64p20_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_25) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_25_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_25 : tree_Hlawka330_advB3Span2Cap64p20_25.Valid model_Hlawka330_advB3Span2Cap64p20_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_25_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_25 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_25.orders model_Hlawka330_advB3Span2Cap64p20_25.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_25.orders model_Hlawka330_advB3Span2Cap64p20_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_25.orders model_Hlawka330_advB3Span2Cap64p20_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_25.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_25.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_25.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_25.signs i (model_Hlawka330_advB3Span2Cap64p20_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_25 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_25 valid_Hlawka330_advB3Span2Cap64p20_25
private def model_Hlawka330_advB3Span2Cap64p20_26 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 50453959827620502833672324418748595008788480739062446162425381982616356909664187828213074926886716527490936012364194034831473164466357627393867933501960126001209011169073931235532835999147967273075462864812187150819137291506811180555 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p20_0_0,cap_Hlawka330_advB3Span2Cap64p20_0_2,cap_Hlawka330_advB3Span2Cap64p20_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_26_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2471279662070801739999014847165824622691175419239092908817248455221760096351726447428121438818788263352641864831182770633968098438902015001054760493701272893351197198173623317719680693216822853230731588718752020925870213254296450736033825764901376 (-28136143851219122781/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_26_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2602426977391555329672581533824651391528221631204357723382173178668210769505964847721758064810522811235363371740161805047094186092686922081877406307095051668603339705166338251484360681801430661130276905103036992684375849257114627717614824384811521 (-2211115286251942894383/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_26_2 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2353122003522337166173167839825640258878678619003042393727160092458499779340837659488640158177230193161028786160657163085611976539916607169440687146395529078919487663934821676948772067016120353668917848096492089740251100802625944275697440577720834 (-1124945809266938051991/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_26 : ChartTree 9 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p20_26_0)
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_26_1)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_26_2))

private theorem support_Hlawka330_advB3Span2Cap64p20_26 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_26.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_26_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_26_0.Valid model_Hlawka330_advB3Span2Cap64p20_26 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_26) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p20_26_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_26_1_valid : leaf_Hlawka330_advB3Span2Cap64p20_26_1.Valid model_Hlawka330_advB3Span2Cap64p20_26 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p20_26_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_26_2_valid : leaf_Hlawka330_advB3Span2Cap64p20_26_2.Valid model_Hlawka330_advB3Span2Cap64p20_26 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p20_26_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_26 : tree_Hlawka330_advB3Span2Cap64p20_26.Valid model_Hlawka330_advB3Span2Cap64p20_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p20_26_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_26_1_valid,leaf_Hlawka330_advB3Span2Cap64p20_26_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_26 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_26.orders model_Hlawka330_advB3Span2Cap64p20_26.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_26.orders model_Hlawka330_advB3Span2Cap64p20_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_26.orders model_Hlawka330_advB3Span2Cap64p20_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_26.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p20_26.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_26.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_26.signs i (model_Hlawka330_advB3Span2Cap64p20_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_26 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_26 valid_Hlawka330_advB3Span2Cap64p20_26
private def model_Hlawka330_advB3Span2Cap64p20_27 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2378045710907066362428360313571008307919170057975091145955748543850823107078641340547361127048382681031085967799749484464170536501497274473960908112025996615217346181398940888292405802491621491055188429927317285994279063234436684781341255789479385699339856847538162170305159512894496482072417867519089653994058572052600503213822156889798164513485074299038987690025877458673605719992253973199084127870891331725043815507174407000873107113264343134026228242291377814981110258457375001552393503277775808068570429413665799297232042246306178154303339 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p20_0_0,cap_Hlawka330_advB3Span2Cap64p20_0_2,cap_Hlawka330_advB3Span2Cap64p20_0_6,cap_Hlawka330_advB3Span2Cap64p20_0_3,cap_Hlawka330_advB3Span2Cap64p20_0_5,cap_Hlawka330_advB3Span2Cap64p20_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_27_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2478332311539346999810701394334462151416217320800834083184337335886028400466068527054729710790152252840467694629996234194283018369639542668480853788035985529981093729037028361215400684519862582585261804441788731643020574593940371475115841337856512 (-225757315323057126999/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2520372840192084956117404030519896179605919504175107391571988152516525863692429407617355940814579438957605899402113223051570465290902117882778550336285827952200202999660908936545620504891953978053726443755994931151795103003896326624304738925539463 (-1102050246587603431917/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2132357642147864833311330636548185967072132063625571463625334819768555485906167779570890692781575143599474680780041010262970819756567925743141863111368535505256137458785949668130710547537227672100519732194639870285421765097175030976035016136012290 (-1128633818634838912659/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 967343362637239629875740021735450040776750403744350981802665881358839093175592740612242742109894501571278658869729353112571954249400257922697413035148356929359112995459822340070304109503969875798428269175820350974112593214863685279218191157617154 (-276112587554699841291/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2787704843174456982870053539868658123569779662399543626703238330228379431012087375117856771037150699850127693297884378773373394197237900732951789142909889279842497975696111842277812931469859493504340612459760971397550341623881930100482743672459395 (-553398366218546925111/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_5 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3075127104798330812137338387362514850149108655172938741764775450841412015190898404885750794887206946908871160095064950246339511866710939840852687773578454579487844944217766456634151722426580868568056913262697819244672989499245399410225791829864583 (-2154051249361583146839/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_6 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2314643653204914091992197131391039067302365769510837845927664458663065596061626457926066650700711858154719940589920292198533599160791238013439588372270617715049727723735336968579648790730629256114229244258631049564365245839786350166522590592004610 (-561132250001638807041/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_27_7 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 967343362637239629875751588896624909633049481560990735206811653913212101045322906347228556056673137809212229917429878642909983402061767418735605840646933039760818589765097728246604336156203558910526007006776836229717738727827776870890036226875906 (-17257036388191736283/3906250000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_27 : ChartTree 21 6 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_1)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_3))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_4)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p20_27_7))))

private theorem support_Hlawka330_advB3Span2Cap64p20_27 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_27.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_0.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p20_27_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_1_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_1.Valid model_Hlawka330_advB3Span2Cap64p20_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p20_27_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_2_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_2.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p20_27_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_3_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_3.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p20_27_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_4_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_4.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p20_27_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_5_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_5.Valid model_Hlawka330_advB3Span2Cap64p20_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p20_27_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_6_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_6.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p20_27_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_27_7_valid : leaf_Hlawka330_advB3Span2Cap64p20_27_7.Valid model_Hlawka330_advB3Span2Cap64p20_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p20_27_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_27 : tree_Hlawka330_advB3Span2Cap64p20_27.Valid model_Hlawka330_advB3Span2Cap64p20_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p20_27_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_27_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_27_2_valid,leaf_Hlawka330_advB3Span2Cap64p20_27_3_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p20_27_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_27_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_27_6_valid,leaf_Hlawka330_advB3Span2Cap64p20_27_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_27 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_27.orders model_Hlawka330_advB3Span2Cap64p20_27.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_27.orders model_Hlawka330_advB3Span2Cap64p20_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_27.orders model_Hlawka330_advB3Span2Cap64p20_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_27.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_1_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p20_27.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_27.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_27.signs i (model_Hlawka330_advB3Span2Cap64p20_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_27 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_27 valid_Hlawka330_advB3Span2Cap64p20_27

private def model_Hlawka330_advB3Span2Cap64p20_28 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_28_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 177692197598492442642155871532750453216741378579061641349726063369267569051985325930987293112401550802503547718868124161531131959349572415963832853254362004295275488769086492661825722020105460365974403369011391672354 (-207549938765412845013/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_28 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_28_0

private theorem support_Hlawka330_advB3Span2Cap64p20_28 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_28.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_28_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_28_0.Valid model_Hlawka330_advB3Span2Cap64p20_28 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_28) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_28_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_28 : tree_Hlawka330_advB3Span2Cap64p20_28.Valid model_Hlawka330_advB3Span2Cap64p20_28 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_28_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_28 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_28.orders model_Hlawka330_advB3Span2Cap64p20_28.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_28.orders model_Hlawka330_advB3Span2Cap64p20_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_28.orders model_Hlawka330_advB3Span2Cap64p20_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_28.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_28.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_28.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_28.signs i (model_Hlawka330_advB3Span2Cap64p20_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_28 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_28 valid_Hlawka330_advB3Span2Cap64p20_28

private def model_Hlawka330_advB3Span2Cap64p20_29 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_29_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 178864771272163102945176624386800107621790598897023013455327478100270849439303124657318679304963134015409299042852868938348135617285179770103476620260575929903721237063877516955204635371717231217877906626818265337857 (-1037749701331020151487/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_29 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p20_29_0

private theorem support_Hlawka330_advB3Span2Cap64p20_29 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_29.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_29_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_29_0.Valid model_Hlawka330_advB3Span2Cap64p20_29 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_29) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p20_29_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_29 : tree_Hlawka330_advB3Span2Cap64p20_29.Valid model_Hlawka330_advB3Span2Cap64p20_29 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p20_29_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_29 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_29.orders model_Hlawka330_advB3Span2Cap64p20_29.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_29.orders model_Hlawka330_advB3Span2Cap64p20_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_29.orders model_Hlawka330_advB3Span2Cap64p20_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_29.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p20_29.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_29.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_29.signs i (model_Hlawka330_advB3Span2Cap64p20_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_29 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_29 valid_Hlawka330_advB3Span2Cap64p20_29
private def model_Hlawka330_advB3Span2Cap64p20_30 : ChartReplay 64 13 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1791855169043105264325589006883022202637013661457966622068978905016564016670033379229354556375296669280876152967436203555057046936633760742532618025465191877616920561418528107482466810557085618332618030360009532993039792221366135463068521532428518988773372447702701014673527762697289700516641511076426507413533916358030381243603279654243 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p20_0_0,cap_Hlawka330_advB3Span2Cap64p20_0_4,cap_Hlawka330_advB3Span2Cap64p20_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p20_30_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2327506826078429311536726475413999666025710233756025551561953278158774470858850659986914416322782772638071476631681954105147327820182191613906478859246476250744264160419622639583114120452167763785572525368871827966465604307292668001979989967819008 (-1124510509069494163293/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_30_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2778561536758821253016853233934659838522620670794066604967413560319951545771977328632190100709670204937247663525150251726340478332565989158435374893905814025433086165109859852647292652270277151077717037183410723549043848873439810436914698377470210 (-1113528480679575653601/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p20_30_2 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 1924922667671650663596318255032380288487175564902947686548348658363704198750212446896894215657489002868170342976465010337137720097990127226085945321008225044910040179153783102367705465540385538489780135461601651981503113104343774736079955015713026 (-565706465063474701959/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p20_30 : ChartTree 13 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p20_30_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_30_1)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p20_30_2))

private theorem support_Hlawka330_advB3Span2Cap64p20_30 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p20_30.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p20_30_0_valid : leaf_Hlawka330_advB3Span2Cap64p20_30_0.Valid model_Hlawka330_advB3Span2Cap64p20_30 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_30) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p20_30_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_30_1_valid : leaf_Hlawka330_advB3Span2Cap64p20_30_1.Valid model_Hlawka330_advB3Span2Cap64p20_30 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_30) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p20_30_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p20_30_2_valid : leaf_Hlawka330_advB3Span2Cap64p20_30_2.Valid model_Hlawka330_advB3Span2Cap64p20_30 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p20_30) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p20_30_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p20_30 : tree_Hlawka330_advB3Span2Cap64p20_30.Valid model_Hlawka330_advB3Span2Cap64p20_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p20_30_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p20_30_1_valid,leaf_Hlawka330_advB3Span2Cap64p20_30_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_30 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p20_30.orders model_Hlawka330_advB3Span2Cap64p20_30.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p20_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p20_30.orders model_Hlawka330_advB3Span2Cap64p20_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p20_30.orders model_Hlawka330_advB3Span2Cap64p20_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p20_30.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p20_0_1_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p20_30.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p20_30.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p20_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p20_30.signs i (model_Hlawka330_advB3Span2Cap64p20_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p20_30 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p20_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p20_30 valid_Hlawka330_advB3Span2Cap64p20_30
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 31) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 31 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 31 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_23 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_24 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_25 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_26 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_27 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_28 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_29 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p20_30 p ha hb X h

#print axioms solution
