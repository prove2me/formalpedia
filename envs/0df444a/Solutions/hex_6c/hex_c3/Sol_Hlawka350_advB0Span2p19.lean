-- Prove2me | solution 1 for Hlawka350.advB0Span2p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:39.349213+00:00
-- url     : https://prove2.me/submissions/172e8c45-1b3b-4562-bc9c-70997cfc9b10

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350B0Span2_47_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_0_valid : cap_adv350B0Span2_47_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_1_valid : cap_adv350B0Span2_47_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_1) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_2_valid : cap_adv350B0Span2_47_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_3_valid : cap_adv350B0Span2_47_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_4_valid : cap_adv350B0Span2_47_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_5_valid : cap_adv350B0Span2_47_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_6_valid : cap_adv350B0Span2_47_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_7_valid : cap_adv350B0Span2_47_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_8_valid : cap_adv350B0Span2_47_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_47_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_47_9_valid : cap_adv350B0Span2_47_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_47_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_47 : ChartReplay 64 99 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 4491615222193247270600369214908344638174927289745970798208039315926141184705742566666095314944959599544708930113581524955949288407489882725808508012242415586883444839576505065169954195075216944317488313419110993182892531684235191102093915296616207368143961352867978762787138766908186596295521579805123669017512084797882845624138912822706889199860722833287312903366721539144801808146678268492610682664366920931024103447072653617844137376422193300724689913036458741300594707374627162001099249784607243240787533404958286764597881807124074404700054953051759424096389586137140536863637411916089336266739326377327651403740492614687520827143262752861326554940381076786254829429240765976668812941869442057769689460292079015011174257297866209604302343503987720692550266723149240450938881469028794891850080248331932809497900716996193001133538129818876197393599134089834512105258058163415109740833388548906442268146024311988107422538726648920494169740860166263943590624420663795176418798075870755726393880689809900672203872158069245889038820390052161208983100702618471621139500794350996741897565463684511146861627508022339162568845768138205320970619386490485814478523434436835333464718849423272749602894614724353394816492459150973768149973455341515052178027960073150222218398385364578935298950214359231875879504590499439996453688980370186258899486663557367628891646919874928770924781462594686337747880143353389570812754465875687250734342956823222006760952412269540710393277660212964025033678605720541040357484261542049601429152357343355218726998986772671138012043668007960854869972773129135592238302186964666742752489793515376372976209118218836019894260349440425884096873871101522761868464675944772333953122559473391234571969730835092612580231533607714649140481164219918311832467928024233742375774902199520651574345132928363582189325289496166273508162675435517630806985706818460626407203721499283153874727372199863296384794112251290622477805469833308468320243652347641911944776575206653424055153734662309329913901876519088317520822469386769861115499659969990770289860523674836919427601339360445935684571218463442969800177838762063730915800785547586434448862421823622853429793895619499848381879536412709217059537746853594453360439855156793710478078534081728312130316742009459277039008215282938565290129282046343207701538209684056786078499209602747590538965749649794976212430700178793519844682919845927606004173801779352276121383437707485187286348821481626737816666048403621612537553182436901215785056087386313167012561155277560752805215492960987025012961627012808741341785030 j.val
  caps := ![cap_adv350B0Span2_47_0,cap_adv350B0Span2_47_1,cap_adv350B0Span2_47_2,cap_adv350B0Span2_47_3,cap_adv350B0Span2_47_4,cap_adv350B0Span2_47_5,cap_adv350B0Span2_47_6,cap_adv350B0Span2_47_7,cap_adv350B0Span2_47_8,cap_adv350B0Span2_47_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_47_0 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 4024817393397635329396982831594648515694354451740210876141876335518744911831512873754653343641673565188281485784919995101065065175663648238141279295315853675752242274592327716877078014902837810837016093993400958659909422307709513311991594082205952 (-23178262774120719/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_1 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3966913215611242915053343354194246740226230310698202524777303888191366968074059577221310844651583230622481236739962900562716074607548738453985713498406160920116343045725404518305089018004031197083290579424382868691023754383637433757529492887273728 (-571120062006028797/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_2 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3978311925814936915049166635224224047245528059902193309750983455063882993641747015989438373637842417397776624161785712090211468903728808854098541399900715955091962776209707565381326682164191156234155446352591067032081720521427652707873885492949120 (-45820891388289693/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_3 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 4008757480636044661092645427054726618135442527767344121995459358009620640756757672153620274011571394180244180097216742229834611733122159700711654875042077312715741738960553838414348221888537509708534899898752438142878613531339452314633155434873090 (-288572203632945849/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_4 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3845667875676384427076189991112900903525443909036477315622005516606524673652398938316616089492500484826186287749111747455767079698514777666811496732401822583484220530594164225752388663363515924789090963885732948343424431357579028959786516863877378 (-138416062954597089/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_5 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3937344999579754553931480540115568685854430637035207209134867063456446232788864606090367021502215925150071414720474234036141147894174943485903006664442972705139672704925991083780402208979848043134933727403428548734115010721321990582113767078121602 (-1133726173335088317/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_6 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3479764412571014408760908739966927256362059556741674668616472380183450002068071916348226764534949778577684077709776012089376986183679182565165073885436034218673355063533750826242994856631922638561785417366451176165202216692625189035458420534247684 (-286516544925617100111/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_7 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3952786454002696390970540759303865067239390438125526420900153904476363260004629739569196644088717148355471691637624023053382973891155966460461427746560088901239509189342539777405910435808151857095791986118801897414348963224637911706997629790552324 (-569086217062823967/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_8 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3254626354667200957586512052273739390068527631733577838124246778855934355753504150368395243742978938617789415045912227180810386617892510622969870712114498275147412455471308562208972406828612752170412638044113576282181339357637322752579284519489796 (-1147319537041186529967/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_9 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2662463252792861744345145165438149925814226038587672815978864760956156986985398326987145990307806777296993409385457979000900053996859187569599385783177251873693925798441666355007517805900834459606894152551586730926628903481684609323255554412671105 (-1143914317936625266227/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_10 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 4027255985254078791267902281525288139172351918273896737672771194970192619609851259776213803708855467342484989165694877025898352729073368142431106529280471560125583847468278180038191246165839716573816770352039950607390586575855479982469078531006592 (-115961531397834553689/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_11 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3069692829317122306048792541719036175134659082066585459769309554202474404099417265335758304138393251131227816773350196962798674081239710239176831246424506192827350523669209037630344810399452944554137267173163798848341470187359770070175998754783494 (-143382179624982336381/31250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_12 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2214034828156425765897191375784309072495493625477731621642626938033104793508439079427907535105372421225206822131810210394631530026819884408879657406059996294638582864368761901167181561997018470221330526484303985298068740223791425251124941626777862 (-56684117838359740557/12500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_13 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3521368029996811714895491359114314374781202863931685102287241415521091273151803494738799536896557502938073616125797909257709695575149361991469854844809977308398088772436021636765562679341436327625103218925822917310854541424322175320210365668753669 (-230160304030724240109/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_14 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2381481016811512329324618323185255212423598642003937030460712648470416326465615285920386771470396309579843631341244533577866244680488117548981603628902909255033694092686814765188231487540910344858427056998323100693911727556340257996234239170420998 (-288367708341063504411/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_15 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1811642479352318047346077811537540601091929866348531387260224141096795069639524303708689919925905979859609202148835309707877320829143798836173176123191566125734935795514710670580743733190294739405092461502698480249825278962407935993190928738169094 (-2263024672009632605283/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_16 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3983042777867340308939167480495095579868763202105352425088560686971514495146900926159976766592140156526133437611385811272481422425978395707508661291069052956109167042635305365012551291352131595435567952089544378290588688008338229285853683956941060 (-1146884487375243849/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_17 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 3172465998081570071611577479054725699015977026250671375859589443931459170590723498031530880008727798136263484103253449120277098075473870456201829906660782856345331537480077503611139213430729522584462933813895367463309875991301125113263627483476228 (-559694947256871364629/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_18 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2366108274193547926390772250185994764974454343574011021560992822035294493055185636962002017796668089878914688096180847500060257554185782835592820308364127004692634004801741287516022854058715595734099483727148021681703517575714496676146355141071108 (-115174814125192122963/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_47_19 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1879328373842431750878566790101684931146796362968930713978144063535894098213702709633577820730258594692317235095079426031853269067480709962737746146261614032279645200128994826886588737708235954543930838910806727187044413215352083106164425261097088 (-2315924333213870212917/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_47 : ChartTree 99 10 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.split 2 false
                (.split 0 false
                  (.split 1 false
                    (.leaf leaf_adv350B0Span2_47_0)
                    (.leaf leaf_adv350B0Span2_47_1))
                  (.leaf leaf_adv350B0Span2_47_2))
                (.leaf leaf_adv350B0Span2_47_3))
              (.leaf leaf_adv350B0Span2_47_4))
            (.leaf leaf_adv350B0Span2_47_5))
          (.leaf leaf_adv350B0Span2_47_6))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv350B0Span2_47_7)
            (.leaf leaf_adv350B0Span2_47_8))
          (.leaf leaf_adv350B0Span2_47_9)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_47_10)
          (.split 2 false
            (.leaf leaf_adv350B0Span2_47_11)
            (.leaf leaf_adv350B0Span2_47_12)))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_47_13)
          (.split 2 false
            (.leaf leaf_adv350B0Span2_47_14)
            (.leaf leaf_adv350B0Span2_47_15)))))
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350B0Span2_47_16)
          (.leaf leaf_adv350B0Span2_47_17))
        (.leaf leaf_adv350B0Span2_47_18))
      (.leaf leaf_adv350B0Span2_47_19))

private theorem support_adv350B0Span2_47 : ∀ j, ((model_adv350B0Span2_47.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_47_0_valid : leaf_adv350B0Span2_47_0.Valid model_adv350B0Span2_47 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_adv350B0Span2_47_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_1_valid : leaf_adv350B0Span2_47_1.Valid model_adv350B0Span2_47 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_47_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_2_valid : leaf_adv350B0Span2_47_2.Valid model_adv350B0Span2_47 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B0Span2_47_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_3_valid : leaf_adv350B0Span2_47_3.Valid model_adv350B0Span2_47 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_47_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_4_valid : leaf_adv350B0Span2_47_4.Valid model_adv350B0Span2_47 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_47_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_5_valid : leaf_adv350B0Span2_47_5.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_47_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_6_valid : leaf_adv350B0Span2_47_6.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_47_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_7_valid : leaf_adv350B0Span2_47_7.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B0Span2_47_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_8_valid : leaf_adv350B0Span2_47_8.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_47_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_9_valid : leaf_adv350B0Span2_47_9.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350B0Span2_47_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_10_valid : leaf_adv350B0Span2_47_10.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B0Span2_47_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_11_valid : leaf_adv350B0Span2_47_11.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_47_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_12_valid : leaf_adv350B0Span2_47_12.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_47_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_13_valid : leaf_adv350B0Span2_47_13.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350B0Span2_47_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_14_valid : leaf_adv350B0Span2_47_14.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_47_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_15_valid : leaf_adv350B0Span2_47_15.Valid model_adv350B0Span2_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_47_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_16_valid : leaf_adv350B0Span2_47_16.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B0Span2_47_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_17_valid : leaf_adv350B0Span2_47_17.Valid model_adv350B0Span2_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B0Span2_47_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_18_valid : leaf_adv350B0Span2_47_18.Valid model_adv350B0Span2_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_47_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_47_19_valid : leaf_adv350B0Span2_47_19.Valid model_adv350B0Span2_47 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_47) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) leaf_adv350B0Span2_47_19 (by decide +kernel)

private theorem valid_adv350B0Span2_47 : tree_adv350B0Span2_47.Valid model_adv350B0Span2_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_47_0_valid,leaf_adv350B0Span2_47_1_valid⟩,leaf_adv350B0Span2_47_2_valid⟩,leaf_adv350B0Span2_47_3_valid⟩,leaf_adv350B0Span2_47_4_valid⟩,leaf_adv350B0Span2_47_5_valid⟩,leaf_adv350B0Span2_47_6_valid⟩,⟨⟨leaf_adv350B0Span2_47_7_valid,leaf_adv350B0Span2_47_8_valid⟩,leaf_adv350B0Span2_47_9_valid⟩⟩,⟨⟨leaf_adv350B0Span2_47_10_valid,⟨leaf_adv350B0Span2_47_11_valid,leaf_adv350B0Span2_47_12_valid⟩⟩,⟨leaf_adv350B0Span2_47_13_valid,⟨leaf_adv350B0Span2_47_14_valid,leaf_adv350B0Span2_47_15_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350B0Span2_47_16_valid,leaf_adv350B0Span2_47_17_valid⟩,leaf_adv350B0Span2_47_18_valid⟩,leaf_adv350B0Span2_47_19_valid⟩⟩

theorem middlePrimal_replay_adv350B0Span2_47 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_47.orders model_adv350B0Span2_47.signs := by
    simpa only [model_adv350B0Span2_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_47.orders model_adv350B0Span2_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_47.orders model_adv350B0Span2_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_47.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_47_0_valid
    · exact cap_adv350B0Span2_47_1_valid
    · exact cap_adv350B0Span2_47_2_valid
    · exact cap_adv350B0Span2_47_3_valid
    · exact cap_adv350B0Span2_47_4_valid
    · exact cap_adv350B0Span2_47_5_valid
    · exact cap_adv350B0Span2_47_6_valid
    · exact cap_adv350B0Span2_47_7_valid
    · exact cap_adv350B0Span2_47_8_valid
    · exact cap_adv350B0Span2_47_9_valid
  have hExtra : model_adv350B0Span2_47.extra.eval (chartPoint p X)≤model_adv350B0Span2_47.extra.bound := by
    simp only [model_adv350B0Span2_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_47.signs i (model_adv350B0Span2_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_47 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_47 valid_adv350B0Span2_47
private def cap_adv350B0Span2_48_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_48_2_valid : cap_adv350B0Span2_48_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_48_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_48 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 82988547162348316107313272449342200147974366998520834323453243440976280953622353122675372850159804059534880436069989910179477754160862047222304098636010351040952607690794846189272143114176226698129891351455995379936031894691842570095959287034442023072661012501591425728378330863902534935782962079280333801532632067431310206677377827536940934736345216546681601586665556676231208547455103413286202283505407506769366063267874611191186564364787315108200046348913276278065663933643231913033967490831074202666208719974599062263316627383325771962219825435573999339614954002520 j.val
  caps := ![cap_adv350B0Span2_47_2,cap_adv350B0Span2_47_4,cap_adv350B0Span2_48_2,cap_adv350B0Span2_47_3,cap_adv350B0Span2_47_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_48_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4001705352106126653995083698649115274963350932110067058149156585661339747160097906323337329405204122288204466099536162313227724842404282212499358389359052297315237352418903668067052067217059282534558466510983882377882306472033083951624426777313536 (-11522582281316043/2500000000000000:ℚ) true)
private def leaf_adv350B0Span2_48_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3809072379887513352545930950861942694918558608972873782163876747659300630865177586115952033722332646131526950866725251949775741355084037912255521063445194795559349659434500442143053369887291184278731835036632694753115375501274112887160088288743554 (-137098891459194561/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_48_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3925603876416159878604043234444418254005972116676014722607469229091520422812423539808151786995646293754269090726813625343091782655608395489591025636137962601126225043407228653532606809534406882795227181514798955401582925781261606141408779946787076 (-1130345436841758363/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_48_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3985554014615397155126698819423654616933345416080011879017309643771935891439989840637992211953274509892051894331228538004261373086624791554747903459743784626879675852883489112878709069273275854843248056031160168681613883477755825528225267211928068 (-1147607557494780237/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_48 : ChartTree 22 5 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv350B0Span2_48_0)
        (.leaf leaf_adv350B0Span2_48_1))
      (.leaf leaf_adv350B0Span2_48_2))
    (.leaf leaf_adv350B0Span2_48_3)

private theorem support_adv350B0Span2_48 : ∀ j, ((model_adv350B0Span2_48.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_48_0_valid : leaf_adv350B0Span2_48_0.Valid model_adv350B0Span2_48 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B0Span2_48_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_48_1_valid : leaf_adv350B0Span2_48_1.Valid model_adv350B0Span2_48 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_48_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_48_2_valid : leaf_adv350B0Span2_48_2.Valid model_adv350B0Span2_48 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_48) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_48_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_48_3_valid : leaf_adv350B0Span2_48_3.Valid model_adv350B0Span2_48 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_48) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B0Span2_48_3 (by decide +kernel)

private theorem valid_adv350B0Span2_48 : tree_adv350B0Span2_48.Valid model_adv350B0Span2_48 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B0Span2_48_0_valid,leaf_adv350B0Span2_48_1_valid⟩,leaf_adv350B0Span2_48_2_valid⟩,leaf_adv350B0Span2_48_3_valid⟩

theorem middlePrimal_replay_adv350B0Span2_48 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_48.orders model_adv350B0Span2_48.signs := by
    simpa only [model_adv350B0Span2_48,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_48.orders model_adv350B0Span2_48.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_48.orders model_adv350B0Span2_48.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_48.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_47_2_valid
    · exact cap_adv350B0Span2_47_4_valid
    · exact cap_adv350B0Span2_48_2_valid
    · exact cap_adv350B0Span2_47_3_valid
    · exact cap_adv350B0Span2_47_7_valid
  have hExtra : model_adv350B0Span2_48.extra.eval (chartPoint p X)≤model_adv350B0Span2_48.extra.bound := by
    simp only [model_adv350B0Span2_48,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_48.signs i (model_adv350B0Span2_48.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_48 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_48,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_48 valid_adv350B0Span2_48
private def model_adv350B0Span2_49 : ChartReplay 64 37 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 3949719444849871020388246573182805051465593248202215301846903095395498899810064753838429377025432648684637508502848544767878139727689054085734320460880463386617282534867155971920185388106291176861717810669467335835416451076144436405055817572164703061851086785578223255332116214815267339207531820901731254230436178387941079046865829893043298961059818940050560396222950090548609164702441237847122270756159556675765885132197173719494795454516355481567076338416102652312997152539824070859601232750984069105467493851261913378045209003139106949618111155614679087943917305234420560411862541579382095606484811709632370068709673342107838469085318817209258188725615565814158626321095999141228479338005237005491848583599261128670987162187548737462940445188070885229623082877691639343139987871867784462876722652809522903487729666782708837522389490646649784938077431807066135164437915532933219504045104629086603733353968009695693923029115628671791283322322279486770583640 j.val
  caps := ![cap_adv350B0Span2_47_2,cap_adv350B0Span2_47_4,cap_adv350B0Span2_47_3,cap_adv350B0Span2_47_7,cap_adv350B0Span2_47_5,cap_adv350B0Span2_47_6,cap_adv350B0Span2_47_8]
  extra := asRow 0 0

private def leaf_adv350B0Span2_49_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 4003077999342839216475669522639934072165295755724571455141596511597667258654781404150778761876527210431502999054342829521723303531922159714686550165504725939667818316925372456570965935651294683966772835371491107070276943076288825126502700332187904 (-576326729554001961/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3884564669946402581976601310061745136439522523817685340329013796230193955184977989393075514508248535335287409325173853183577088765417799352505902622210039126040378859044813662678168540384190716893507801954562881948773946609400130743437891228422274 (-1118528537558436213/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3973741705188345010820084356327455729287920309790328882144256165861664112886120271171350815892373856232454685508427577949368683756430228190445796958857400835381269124236524505862218091579149924654336654611043755472945660379204430199561769020653827 (-1144206303939608661/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3957770325946509049640192162072722486671882471308166379459533034636938629406896427575143029226617456879318800073580550615538824064401209730197510493918941143110155763860304373986202191470154390770736502279812498891323653108811833754175349235642503 (-5698037449423269/1250000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3790343959006201440348176572755694680936366810412685003956387250382369411437873636389685818830641076415725828051737151714648603740332596965012222988121234117378860685111420832770581155973355288110420471125110273084310750629861211711649421144728069 (-573513868723403614503/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2413172813111352802692986019985405865401533509292083665262577307503292651631737542699984410198856640711100616766415256798683938598579796154289650978511371004513274057581487599140954986939890846971763577950259888067913221612507105531985531972542981 (-1117992670629510669477/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3864698857712587601563222761153165254462480577792738267606078133425004373870152160599788124294572857400193341781920933249199185965854717479111716327110089993224066020331409555593594850451800036358116300623357874369854746252310014916547662682472583 (-2225616668061878037/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3703505755873522873505978387049734599558457735003341542107587626654675395044348757722813894505554104935964434075433216874962343475027551040244879749935992756915756839001033852586226437130144844218988156046041283466254934949649802147664150969892997 (-2132788205088657663/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3236985835968772926122150326580636456366112504576439228851083055548455246327056322635146570084265021444460974183292838957455553319318362041116839576090168351546098105791137065208395967846042546443642526705767400017024765389820368823161215528505861 (-449055946189241266191/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_49_9 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2413172839158284181129951479593351529476628225705304080682474672611305605122264573096982660499110962613700729747291358149494839132547195671627085158416026653374558511864975035256374660664593834047607781213299128602500355959644726273892595118821893 (-2235985361702420042151/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_49 : ChartTree 37 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_49_0)
          (.leaf leaf_adv350B0Span2_49_1))
        (.leaf leaf_adv350B0Span2_49_2))
      (.split 1 true
        (.leaf leaf_adv350B0Span2_49_3)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_49_4)
          (.leaf leaf_adv350B0Span2_49_5))))
    (.split 1 true
      (.leaf leaf_adv350B0Span2_49_6)
      (.split 1 false
        (.leaf leaf_adv350B0Span2_49_7)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_49_8)
          (.leaf leaf_adv350B0Span2_49_9))))

private theorem support_adv350B0Span2_49 : ∀ j, ((model_adv350B0Span2_49.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_49_0_valid : leaf_adv350B0Span2_49_0.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B0Span2_49_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_1_valid : leaf_adv350B0Span2_49_1.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_49_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_2_valid : leaf_adv350B0Span2_49_2.Valid model_adv350B0Span2_49 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_49_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_3_valid : leaf_adv350B0Span2_49_3.Valid model_adv350B0Span2_49 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_49_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_4_valid : leaf_adv350B0Span2_49_4.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B0Span2_49_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_5_valid : leaf_adv350B0Span2_49_5.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B0Span2_49_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_6_valid : leaf_adv350B0Span2_49_6.Valid model_adv350B0Span2_49 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) leaf_adv350B0Span2_49_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_7_valid : leaf_adv350B0Span2_49_7.Valid model_adv350B0Span2_49 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv350B0Span2_49_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_8_valid : leaf_adv350B0Span2_49_8.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B0Span2_49_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_49_9_valid : leaf_adv350B0Span2_49_9.Valid model_adv350B0Span2_49 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_49) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B0Span2_49_9 (by decide +kernel)

private theorem valid_adv350B0Span2_49 : tree_adv350B0Span2_49.Valid model_adv350B0Span2_49 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_49_0_valid,leaf_adv350B0Span2_49_1_valid⟩,leaf_adv350B0Span2_49_2_valid⟩,⟨leaf_adv350B0Span2_49_3_valid,⟨leaf_adv350B0Span2_49_4_valid,leaf_adv350B0Span2_49_5_valid⟩⟩⟩,⟨leaf_adv350B0Span2_49_6_valid,⟨leaf_adv350B0Span2_49_7_valid,⟨leaf_adv350B0Span2_49_8_valid,leaf_adv350B0Span2_49_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_49 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_49.orders model_adv350B0Span2_49.signs := by
    simpa only [model_adv350B0Span2_49,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_49.orders model_adv350B0Span2_49.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_49.orders model_adv350B0Span2_49.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_49.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_47_2_valid
    · exact cap_adv350B0Span2_47_4_valid
    · exact cap_adv350B0Span2_47_3_valid
    · exact cap_adv350B0Span2_47_7_valid
    · exact cap_adv350B0Span2_47_5_valid
    · exact cap_adv350B0Span2_47_6_valid
    · exact cap_adv350B0Span2_47_8_valid
  have hExtra : model_adv350B0Span2_49.extra.eval (chartPoint p X)≤model_adv350B0Span2_49.extra.bound := by
    simp only [model_adv350B0Span2_49,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_49.signs i (model_adv350B0Span2_49.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_49 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_49,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_49 valid_adv350B0Span2_49
private def model_adv350B0Span2_50 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 5596884999553651576132861172516466674902891072998144114405883762387460322862640925834115186661318904895974182933502039480359967241326862102249496830487957782749067882164015650053454098431297448375864155879740525820620467679939775923046157895269566193353646392545683962275035281910073097972388223733539085865731202668816588667426190715466621318640514304673364778487359049355323771568073924968200593728858179749793710859342434202295289109447197233384675107035830546347 j.val
  caps := ![cap_adv350B0Span2_48_2,cap_adv350B0Span2_47_2,cap_adv350B0Span2_47_5,cap_adv350B0Span2_47_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_50_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4018004558026291567101164625786431330754071755733695829512783617229764967906955757475258500773130671369252289231479567170719005168610393145302489309949955935573556632387069805783849990402725595838492257586175443640889067222681236836072847874031872 (-23139028870332489/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_50_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3855035472218119703656181257207647183587013567812659583054726257468429853940823677469200065280665063887396146548322625385340831994427495271147880615929960935957226586972704713667509181712141878213003244132974560329713396433406701196578238926319746 (-2220051674116996389/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_50_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3700057376581400060964390374625502311158477802940925341964848014396299989838441693469080934113632710195927524619318822929996858951361155255567736234359066190923798567475546901637909342201961345393089342554081552036225947017482632404866136076681346 (-266350288494935397/62500000000000000:ℚ) true)

private def tree_adv350B0Span2_50 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B0Span2_50_0)
      (.leaf leaf_adv350B0Span2_50_1))
    (.leaf leaf_adv350B0Span2_50_2)

private theorem support_adv350B0Span2_50 : ∀ j, ((model_adv350B0Span2_50.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_50_0_valid : leaf_adv350B0Span2_50_0.Valid model_adv350B0Span2_50 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_50) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B0Span2_50_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_50_1_valid : leaf_adv350B0Span2_50_1.Valid model_adv350B0Span2_50 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_50) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_50_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_50_2_valid : leaf_adv350B0Span2_50_2.Valid model_adv350B0Span2_50 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_50) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_50_2 (by decide +kernel)

private theorem valid_adv350B0Span2_50 : tree_adv350B0Span2_50.Valid model_adv350B0Span2_50 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_50_0_valid,leaf_adv350B0Span2_50_1_valid⟩,leaf_adv350B0Span2_50_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_50 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_50.orders model_adv350B0Span2_50.signs := by
    simpa only [model_adv350B0Span2_50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_50.orders model_adv350B0Span2_50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_50.orders model_adv350B0Span2_50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_50.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_48_2_valid
    · exact cap_adv350B0Span2_47_2_valid
    · exact cap_adv350B0Span2_47_5_valid
    · exact cap_adv350B0Span2_47_9_valid
  have hExtra : model_adv350B0Span2_50.extra.eval (chartPoint p X)≤model_adv350B0Span2_50.extra.bound := by
    simp only [model_adv350B0Span2_50,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_50.signs i (model_adv350B0Span2_50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_50 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_50 valid_adv350B0Span2_50
private def model_adv350B0Span2_51 : ChartReplay 64 26 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 7814998299505475499654969937771256972091028304193683172999308909903041622586038534261523922641626115535486319827454626096920694442127851006771463295322643089171212547224028959774165292259857471601838988072239431430099378542675452636770716388327915195119661768833264381834833966644248563004066455557133316753038969869836703180671497928732096318194692544251872235655333602679961556296326744271980578620026301584650375869560339358757542245865415006419206436980368179448419020516565587404431792711398773916100281301934641732466670274342999600330381883318331213168535896157319752127519699034426232717296169211606448609498924243786791017625052172412267918330504367337963487396664 j.val
  caps := ![cap_adv350B0Span2_47_2,cap_adv350B0Span2_47_5,cap_adv350B0Span2_47_9,cap_adv350B0Span2_48_2]
  extra := asRow 0 0

private def leaf_adv350B0Span2_51_0 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 4025819757457872332273834969696551656055036073647878852734277014890573105319164822544993977022887724672573496681756774267499900507710450925501876313034679351048154973442828690744018628675220107298597043547325508119894985754988464121186580826951810 (-2318403537196422039/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_51_1 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3560328404826324753242114063940797298809494813557789187075334182789759232054397988077026171646629773635136866838448311357609456679166149532917804688315968217040911475600888246209985013193067565208229363854148923326352757451369377470400771693932672 (-2050334701611801969/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_51_2 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3172213655410375939545250937553599989325602612947444809169299297397344774323615407421545793519293508358891569039711171679513017879890135675621286905539485228789051945698251871297566314206997603821892902189318911406240166995443188629792749305491584 (-61773996542549183889/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_51_3 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3372164356718171832300206828759918627197392097293940960891200351941343267763251266158098095550328382698828741174980411790069540807480345120636652857664354834642167682026691223103626667513471995684935190977929359142638322617245513244346218883072130 (-4854935383676337/1250000000000000:ℚ) true)
private def leaf_adv350B0Span2_51_4 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3880463424319278923874278991290076908298840663915289694209699243686099462700872177765969146608689601231311470165115873454638571715960984895980425012755429500030123287264079629220503198949230108124766400095189595147521090833702289421843938421850242 (-2234695221791024637/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_51_5 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3867177509749491860325315818978839698519431699354390265283686020092658948707837063892128611333187769852012588094086924083012767726914904440638371873855845767411423612401104308495209716741963592335548454217604261014677593893498596613976661270433922 (-4454088148183221/1000000000000000:ℚ) true)

private def tree_adv350B0Span2_51 : ChartTree 26 4 :=
  .split 2 true
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_51_0)
            (.leaf leaf_adv350B0Span2_51_1))
          (.leaf leaf_adv350B0Span2_51_2))
        (.leaf leaf_adv350B0Span2_51_3))
      (.leaf leaf_adv350B0Span2_51_4))
    (.leaf leaf_adv350B0Span2_51_5)

private theorem support_adv350B0Span2_51 : ∀ j, ((model_adv350B0Span2_51.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_51_0_valid : leaf_adv350B0Span2_51_0.Valid model_adv350B0Span2_51 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_51_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_51_1_valid : leaf_adv350B0Span2_51_1.Valid model_adv350B0Span2_51 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_51_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_51_2_valid : leaf_adv350B0Span2_51_2.Valid model_adv350B0Span2_51 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_51_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_51_3_valid : leaf_adv350B0Span2_51_3.Valid model_adv350B0Span2_51 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_51_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_51_4_valid : leaf_adv350B0Span2_51_4.Valid model_adv350B0Span2_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_51_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_51_5_valid : leaf_adv350B0Span2_51_5.Valid model_adv350B0Span2_51 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_51) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_51_5 (by decide +kernel)

private theorem valid_adv350B0Span2_51 : tree_adv350B0Span2_51.Valid model_adv350B0Span2_51 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B0Span2_51_0_valid,leaf_adv350B0Span2_51_1_valid⟩,leaf_adv350B0Span2_51_2_valid⟩,leaf_adv350B0Span2_51_3_valid⟩,leaf_adv350B0Span2_51_4_valid⟩,leaf_adv350B0Span2_51_5_valid⟩

theorem middlePrimal_replay_adv350B0Span2_51 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_51.orders model_adv350B0Span2_51.signs := by
    simpa only [model_adv350B0Span2_51,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_51.orders model_adv350B0Span2_51.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_51.orders model_adv350B0Span2_51.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_51.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_47_2_valid
    · exact cap_adv350B0Span2_47_5_valid
    · exact cap_adv350B0Span2_47_9_valid
    · exact cap_adv350B0Span2_48_2_valid
  have hExtra : model_adv350B0Span2_51.extra.eval (chartPoint p X)≤model_adv350B0Span2_51.extra.bound := by
    simp only [model_adv350B0Span2_51,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_51.signs i (model_adv350B0Span2_51.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_51 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_51,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_51 valid_adv350B0Span2_51

private def model_adv350B0Span2_52 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 19413897820163782958938667369036823869516261846268386078660969705063329783446430082978264971077286096811 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_52_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 2265494049130917422861786958696564997857989488197275793907455604747806522684603594353259248508123631366446623753944121783771505496804948111583521533361469326106367811585 (-575779636409620913/125000000000000000:ℚ) true)

private def tree_adv350B0Span2_52 : ChartTree 4 0 :=
  .leaf leaf_adv350B0Span2_52_0

private theorem support_adv350B0Span2_52 : ∀ j, ((model_adv350B0Span2_52.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_52_0_valid : leaf_adv350B0Span2_52_0.Valid model_adv350B0Span2_52 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_52) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_52_0 (by decide +kernel)

private theorem valid_adv350B0Span2_52 : tree_adv350B0Span2_52.Valid model_adv350B0Span2_52 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_52_0_valid

theorem middlePrimal_replay_adv350B0Span2_52 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_52.orders model_adv350B0Span2_52.signs := by
    simpa only [model_adv350B0Span2_52,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_52.orders model_adv350B0Span2_52.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_52.orders model_adv350B0Span2_52.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_52.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_52.extra.eval (chartPoint p X)≤model_adv350B0Span2_52.extra.bound := by
    simp only [model_adv350B0Span2_52,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_52.signs i (model_adv350B0Span2_52.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_52 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_52,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_52 valid_adv350B0Span2_52
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_47 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_48 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_49 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_50 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_51 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_52 p ha hb X h

#print axioms solution
