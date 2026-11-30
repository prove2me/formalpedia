-- Prove2me | solution 1 for Hlawka320.advB0Span6p0Region3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T22:54:04.41583+00:00
-- url     : https://prove2.me/submissions/5696207d-cb7a-4b4e-b30f-be0aacf4acbd

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span6N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113787100964, 10113787100967), (10227975282692, 10227975282695), (10342562857360, 10342562857363),
  (10457548157099, 10457548157102), (10572929533610, 10572929533613), (10688705357789, 10688705357792), (10804874019362, 10804874019365),
  (10921433926526, 10921433926529), (11038383505607, 11038383505610), (11155721200719, 11155721200722), (11273445473438, 11273445473441),
  (11391554802481, 11391554802484), (11510047683390, 11510047683393), (11628922628235, 11628922628238), (11748178165309, 11748178165312),
  (11867812838846, 11867812838849), (11987825208733, 11987825208736), (12108213850237, 12108213850240), (12228977353738, 12228977353741),
  (12350114324465, 12350114324468), (12471623382238, 12471623382241), (12593503161224, 12593503161227), (12715752309688, 12715752309691),
  (12838369489756, 12838369489759), (12961353377185, 12961353377188), (13084702661132, 13084702661135), (13208416043935, 13208416043938),
  (13332492240896, 13332492240899), (13456929980066, 13456929980069), (13581728002043, 13581728002046), (13706885059765, 13706885059768),
  (13832399918315, 13832399918318), (13958271354725, 13958271354728), (14084498157790, 14084498157793), (14211079127879, 14211079127882),
  (14338013076756, 14338013076759), (14465298827405, 14465298827408), (14592935213852, 14592935213855), (14720921081000, 14720921081003),
  (14849255284457, 14849255284460), (14977936690382, 14977936690385), (15106964175318, 15106964175321), (15236336626040, 15236336626043),
  (15366052939402, 15366052939405), (15496112022188, 15496112022191), (15626512790963, 15626512790966), (15757254171934, 15757254171937),
  (15888335100807, 15888335100810), (16019754522648, 16019754522651), (16151511391751, 16151511391754), (16283604671506, 16283604671509),
  (16416033334266, 16416033334269), (16548796361222, 16548796361225), (16681892742282, 16681892742285), (16815321475941, 16815321475944),
  (16949081569171, 16949081569174), (17083172037293, 17083172037296), (17217591903872, 17217591903875), (17352340200599, 17352340200602),
  (17487415967177, 17487415967180), (17622818251221, 17622818251224), (17758546108143, 17758546108146), (17894598601053, 17894598601056),
  (18030974800651, 18030974800654), (18167673785133, 18167673785136), (18304694640086, 18304694640089), (18442036458393, 18442036458396),
  (18579698340139, 18579698340142), (18717679392514, 18717679392517), (18855978729727, 18855978729730), (18994595472907, 18994595472910),
  (19133528750023, 19133528750026), (19272777695791, 19272777695794), (19412341451591, 19412341451594), (19552219165381, 19552219165384),
  (19692409991619, 19692409991622), (19832913091175, 19832913091178), (19973727631256, 19973727631259), (20114852785328, 20114852785331),
  (20256287733034, 20256287733037), (20398031660125, 20398031660128), (20540083758380, 20540083758383), (20682443225535, 20682443225538),
  (20825109265211, 20825109265214), (20968081086846, 20968081086849), (21111357905618, 21111357905621), (21254938942384, 21254938942387),
  (21398823423611, 21398823423614), (21543010581305, 21543010581308), (21687499652953, 21687499652956), (21832289881454, 21832289881457),
  (21977380515059, 21977380515062), (22122770807306, 22122770807309), (22268460016961, 22268460016964), (22414447407958, 22414447407961),
  (22560732249340, 22560732249343), (22707313815199, 22707313815202), (22854191384621, 22854191384624), (23001364241629, 23001364241632),
  (23148831675128, 23148831675131), (23296592978848, 23296592978851), (23444647451294, 23444647451297), (23592994395691, 23592994395694),
  (23741633119932, 23741633119935), (23890562936526, 23890562936529), (24039783162550, 24039783162553), (24189293119596, 24189293119599),
  (24339092133725, 24339092133728), (24489179535417, 24489179535420), (24639554659524, 24639554659527), (24790216845223, 24790216845226),
  (24941165435970, 24941165435973), (25092399779455, 25092399779458), (25243919227556, 25243919227559), (25395723136296, 25395723136299),
  (25547810865799, 25547810865802), (25700181780249, 25700181780252), (25852835247843, 25852835247846), (26005770640755, 26005770640758),
  (26158987335092, 26158987335095), (26312484710854, 26312484710857), (26466262151894, 26466262151897), (26620319045879, 26620319045882),
  (26774654784252, 26774654784255), (26929268762192, 26929268762195), (27084160378579, 27084160378582), (27239329035954, 27239329035957),
  (27394774140483, 27394774140486)
]

def supportGridAdverse375BLower320B0Span6N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B0Span6N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span6N128 : supportGridAdverse375BLower320B0Span6N128.Valid (205/141:ℚ) (205/141:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2049/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (60431634237/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1676519066967/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (310431634237/250000000000 : ℝ) ^ (2049/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(310431634237/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(2049/640:ℚ)) ⟨310431634237, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14093784436447/10000000000000 : ℝ) ^ (2049/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14093784436447/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2049/640:ℚ)) ⟨14093784436447, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2049/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(39735883/34150000:ℚ),(98552237/42687500:ℚ),(709413/1000000:ℚ),(60431634237/250000000000:ℚ),(1676519066967/10000000000000:ℚ)⟩
private def cap_Hlawka320_advB0Span6p0Region3Part0_0 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(205946311737/250000000000:ℚ),(41794129/100000000:ℚ),(171267/12500000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_0_valid : cap_Hlawka320_advB0Span6p0Region3Part0_0.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_0) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000011089/10000000000000:ℚ),(3275589/50000000:ℚ),(3275589/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_1_valid : cap_Hlawka320_advB0Span6p0Region3Part0_1.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_1) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(500724173117/625000000000:ℚ),(20783207/50000000:ℚ),(5438097/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_2_valid : cap_Hlawka320_advB0Span6p0Region3Part0_2.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_2) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(514865779367/625000000000:ℚ),(41794129/100000000:ℚ),(1224633/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_3_valid : cap_Hlawka320_advB0Span6p0Region3Part0_3.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_3) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(514865779367/625000000000:ℚ),(1224633/20000000:ℚ),(41794129/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_4_valid : cap_Hlawka320_advB0Span6p0Region3Part0_4.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_4) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(415791854367/625000000000:ℚ),(1592419/4000000:ℚ),(1592419/4000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_5_valid : cap_Hlawka320_advB0Span6p0Region3Part0_5.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_5) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(133564258123/156250000000:ℚ),(30835899/100000000:ℚ),(5438097/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_6_valid : cap_Hlawka320_advB0Span6p0Region3Part0_6.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_6) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011089/10000000000000:ℚ),(3275589/50000000:ℚ),(147031/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_7_valid : cap_Hlawka320_advB0Span6p0Region3Part0_7.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_7) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976930633193/10000000000000:ℚ),(52296929/100000000:ℚ),(9340379/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_8_valid : cap_Hlawka320_advB0Span6p0Region3Part0_8.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_8) (p:=(2049/640:ℚ)) (caps:=![⟨(1990539638997/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(152280572129/156250000000:ℚ),(6501091/100000000:ℚ),(5816023/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_9_valid : cap_Hlawka320_advB0Span6p0Region3Part0_9.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_9) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(34280112187/39062500000:ℚ),(7759251/25000000:ℚ),(1224633/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_10_valid : cap_Hlawka320_advB0Span6p0Region3Part0_10.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_10) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_11 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3581069940431/5000000000000:ℚ),(10510251/20000000:ℚ),(1050941/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_11_valid : cap_Hlawka320_advB0Span6p0Region3Part0_11.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_11) (p:=(2049/640:ℚ)) (caps:=![⟨(1990539638997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(543505144031/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(274240897383/312500000000:ℚ),(7759251/25000000:ℚ),(171267/12500000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_12_valid : cap_Hlawka320_advB0Span6p0Region3Part0_12.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_12) (p:=(2049/640:ℚ)) (caps:=![⟨(543505144031/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(543505144031/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span6p0Region3Part0_13 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162139883193/10000000000000:ℚ),(10510251/20000000:ℚ),(1169031/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span6p0Region3Part0_13_valid : cap_Hlawka320_advB0Span6p0Region3Part0_13.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span6p0Region3Part0_13) (p:=(2049/640:ℚ)) (caps:=![⟨(1990539638997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1990539638997/5000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka320_advB0Span6p0Region3Part0 : ChartReplay 128 107 14 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span6N128 (by decide) (205/141:ℚ) 4489698000138220240399721053940646762246421039647361533933253830737088089685494832184695727249044837572011295635096654392783258599810085158854575448968604014889039937997777388987469906074328746703772422680406530219964302636145049873547145350443165904334978209484306164851616756026560992354888399069016038508962697858163983955691798459402656020414787959951851829669720518566486531782178720135696072857036774202292340645952010015386939775440546303171519264726695071549106549297209338192172899531004701504269946593856071171622226102460057811160283494454366459728408452770475195799436325862796372170290716169382651465926316166043944370461601278759323579906863363752846615852346445239402103727444274497533942650526125176480097225071647140278688786109802324250505290064374583914221069645296538987309961898030774567479029761592242962603708588504201096865262764875378807918348184316010491936238264789207870604266793686039497366687930036969004511874601895082518017653052140918255348202513084592914833270003556708678970597032890084796458098018955258047427170902234542173268563614524626742191837234142645707847467455062410112157458368421935335846797999078519517803909920763560186009673199055868326097325108935006622721460439273855230402420903218302391322641864246801540720922846070083825157554885594460993694323638876202734642459208660911836769959645363629017694096277286793229796246449671719373362089422956771790389657684395716169062968681929637768676971142550460076683428277948530332085156671014427981148828538541470440496412675337464849158406199327372058737587571992436225245472406224283842666902162272369150579351196633347752988805508200695365861155903822780388715523371251293525673247549146166035730484934311206686881657484856245506533126677928489158216716985526039944233543194978275940948751655198254764326734023825993243850711695899172649063987322182401504351757546334934886364278870859669534421068895111800895871308336538167346791874388977422675120461871225018529782692952405821325378086979305870886794826349912807715041044938793788862781716539378913837283720371648228754713375770290099408930939123011905683654216119362808339881936687534374062458383813812610928449558477120438404167784122988009653306426387905030616607992263154001680815230312710064552320041336274929244384396478576346226390053941857571704909827319256388370493785132057483640947674278867694536663542189726159330565312507838065370576281347698431756373887840718244229368314335569054131660401010106177525286655446023851789218746228611112503781129633689116496060355556565268610398475283680304714842188681740373075886298244118370855244641176538947137529263743295181596257581142538784681868243517934304616494258037574417835752486010439740495473188793925327602163171318798305629513011735054233532589159009477511411 j.val
  caps := ![cap_Hlawka320_advB0Span6p0Region3Part0_0,cap_Hlawka320_advB0Span6p0Region3Part0_1,cap_Hlawka320_advB0Span6p0Region3Part0_2,cap_Hlawka320_advB0Span6p0Region3Part0_3,cap_Hlawka320_advB0Span6p0Region3Part0_4,cap_Hlawka320_advB0Span6p0Region3Part0_5,cap_Hlawka320_advB0Span6p0Region3Part0_6,cap_Hlawka320_advB0Span6p0Region3Part0_7,cap_Hlawka320_advB0Span6p0Region3Part0_8,cap_Hlawka320_advB0Span6p0Region3Part0_9,cap_Hlawka320_advB0Span6p0Region3Part0_10,cap_Hlawka320_advB0Span6p0Region3Part0_11,cap_Hlawka320_advB0Span6p0Region3Part0_12,cap_Hlawka320_advB0Span6p0Region3Part0_13]
  extra := asRow 0 0

private def leaf_Hlawka320_advB0Span6p0Region3Part0_0 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 3134222486897453736724713380974383734236618426212928905717452872821128983971756866588106044111555515556043395142721618019187186612585007593857429307568253483744411069056695095852876628852394598268006715432455475906040899178395039238225727419641986 (-271374198379206789879541/68300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_1 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2429281642010072711018987863382922477394262296447920157326471785592375709240311006551708563312165512826710330722498668206771260697117020326288734705431312025821000226755940056376233755477252661962576221892252263879899933505648079648218187880894722 (-2718207347180685051/683000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_2 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2178951434874867471870285018382396155564526159980670365963639341459693913809963761551593532647602043121540859274990004024126347696943157553169677513985233520710870529686976481929366006340663502906430579605460277313263015160679351608275134187737347 (-1355750124245327036271017/341500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_3 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2429702247857971792010818322114097426532497737199079125198333058241679659702488714438615099954134476987150847579857013169774058995876929363442633373970994577893010273361057601028860382595457780275362283644264193986038561365987616279695508350140675 (-270526379490886185781909/68300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_4 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2355120089675308427734871581187580248208653419874303538464808826261048099301924937685288424666820827819571489171867409475561755691364061257884124756236862799571437120349309292791391230599760706610020731403803604338506203972903963706538780235776131 (-267677586375418269891661/68300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_5 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 937295804927593069457659315884078572167854605226007507343821743074702378082326078442402201868982819071381678851974276836604156970765248443074823260251656454713088103235685511330049041515171452295190157628400564193552901673946537005311119554941190 (-1341643347119252299879559/341500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_6 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 1372741787791731466739849138712965616311440938886382080494541109372056624790552235879508891760296753042455156418877905306372383166825968899732198462717670601190140970682318780945949939153030354889301008771979849025728429948025039981216291615838472 (-269559639732310426536459/68300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_7 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2225951637872169136676101596639306317218539339259971504278064426077036453560090088655161826142106032645914471014594402551648337453925775539404137877126594322778140008217271839646803150723895637388050717194562787894338079857623805996745659252932739 (-8321584673102076720023/2134375000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_8 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2349163208562922469047830638577374855860861923886480175097443592226553634693351247828304775387093459994275076015425584099783425351797752303147438937615278864978715025584960695685799554193599149700313747198116654601723068480995921189030655635394826 (-339877482192938556633271/85375000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_9 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 142611977073278379739931564424016109127810454090075183391868362421840908766676395549189219312160006024212744342564725036568337587458839234417002700176651070571857884607439050809327183435715134949904926412514701807666826482210716078810743090147594 (-10498619189921710400917/2667968750000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_10 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2080199078813446573224338951811801619918333165806793089454745267524851911700478380298778474090680982890451275438112574098117385194896680494573126668442561649582662445376345686028495223490357431503211649643330590292538219966288271547155794543939850 (-1346471943291287641013709/341500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_11 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 965821388342933541661411403751685654301535322725581306267307968971187449137750540733420764367984039944937100442063207377253162285340560729737950851645831499766398795583794417665201247995732922035997232444670826066689600290183005596069305974427914 (-16861412363713014723421/4268750000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_12 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2046865283959509603956807916221518632931140762431968502322235499548596217098490975250953998430671621067237827976962939800884678099523459446949304599664590194773664002514422940062315719142245140647728131653410590341878568972169996885246344569196811 (-134546912269006804328923/34150000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_13 : ReplayLeaf 107 14 := (decodeReplayLeaf 13 13318530160598890916987826636866499880392414084361836884633329433860350087686529925953779616547622624636359558577635934775452310177717070784351194315474030184847604876634204077554325770770968999886977 (-1346474140567411014301099/341500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_14 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 2185628617827592690350960990882417585536448859514164324962858622883036267438360368801258018752434337184889490860774659876000545964764401641577885431778007019427134853033977774954672961884262434922038059940254087506955933742576185164725100454514955 (-678130740664526445716277/170750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_15 : ReplayLeaf 107 14 := (decodeReplayLeaf 16 1012697008867451693299833065891901392773123340582776880916474412093753836393062394052943055615956170480112447289420718542081572276443880746197635153764282824031572502628695400094123824933393521530757177583427300782088266674708039480582427310874753 (-675655013356269483444657/170750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_16 : ReplayLeaf 107 14 := (decodeReplayLeaf 11 1076207484471888498066805620247267011581831232601423487217779312468572026135979921439080260776703729046941055690125795491367839779944568419031495795044749684560201158915 (-84748341788028613705911/21343750000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span6p0Region3Part0_17 : ReplayLeaf 107 14 := (decodeReplayLeaf 11 1076207484471888498066805620247267011581831232601423487217779311510823941840051169117292006899923687362505606354549020621767899377288775859148951732049846799331478376707 (-84748342046768154651141/21343750000000000000000:ℚ) true)

private def tree_Hlawka320_advB0Span6p0Region3Part0 : ChartTree 107 14 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_0)
          (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_1))
        (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_2))
      (.split 2 false
        (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_3)
        (.split 0 true
          (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_4)
          (.split 1 true
            (.split 0 false
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_5)
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_6))
            (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_7)))))
    (.split 2 true
      (.split 0 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_8)
            (.split 1 false
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_9)
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_10)))
          (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_11))
        (.split 2 false
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_12)
              (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_13))
            (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_14))
          (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_15)))
      (.split 2 false
        (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_16)
        (.leaf leaf_Hlawka320_advB0Span6p0Region3Part0_17)))

private theorem support_Hlawka320_advB0Span6p0Region3Part0 : ∀ j, ((model_Hlawka320_advB0Span6p0Region3Part0.support j).witness).Valid supportGridAdverse375BLower320B0Span6N128 (205/141:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_0_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_0.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false) leaf_Hlawka320_advB0Span6p0Region3Part0_0 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_1_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_1.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka320_advB0Span6p0Region3Part0_1 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_2_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_2.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_2 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_3_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_3.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka320_advB0Span6p0Region3Part0_3 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_4_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_4.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false) leaf_Hlawka320_advB0Span6p0Region3Part0_4 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_5_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_5.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka320_advB0Span6p0Region3Part0_5 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_6_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_6.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_6 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_7_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_7.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka320_advB0Span6p0Region3Part0_7 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_8_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_8.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka320_advB0Span6p0Region3Part0_8 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_9_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_9.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka320_advB0Span6p0Region3Part0_9 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_10_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_10.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 1 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_10 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_11_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_11.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_11 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_12_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_12.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_Hlawka320_advB0Span6p0Region3Part0_12 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_13_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_13.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_13 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_14_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_14.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true) leaf_Hlawka320_advB0Span6p0Region3Part0_14 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_15_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_15.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_15 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_16_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_16.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka320_advB0Span6p0Region3Part0_16 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span6p0Region3Part0_17_valid : leaf_Hlawka320_advB0Span6p0Region3Part0_17.Valid model_Hlawka320_advB0Span6p0Region3Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span6p0Region3Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka320_advB0Span6p0Region3Part0_17 (by decide +kernel)

private theorem valid_Hlawka320_advB0Span6p0Region3Part0 : tree_Hlawka320_advB0Span6p0Region3Part0.Valid model_Hlawka320_advB0Span6p0Region3Part0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false) := by
  exact ⟨⟨⟨⟨leaf_Hlawka320_advB0Span6p0Region3Part0_0_valid,leaf_Hlawka320_advB0Span6p0Region3Part0_1_valid⟩,leaf_Hlawka320_advB0Span6p0Region3Part0_2_valid⟩,⟨leaf_Hlawka320_advB0Span6p0Region3Part0_3_valid,⟨leaf_Hlawka320_advB0Span6p0Region3Part0_4_valid,⟨⟨leaf_Hlawka320_advB0Span6p0Region3Part0_5_valid,leaf_Hlawka320_advB0Span6p0Region3Part0_6_valid⟩,leaf_Hlawka320_advB0Span6p0Region3Part0_7_valid⟩⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka320_advB0Span6p0Region3Part0_8_valid,⟨leaf_Hlawka320_advB0Span6p0Region3Part0_9_valid,leaf_Hlawka320_advB0Span6p0Region3Part0_10_valid⟩⟩,leaf_Hlawka320_advB0Span6p0Region3Part0_11_valid⟩,⟨⟨⟨leaf_Hlawka320_advB0Span6p0Region3Part0_12_valid,leaf_Hlawka320_advB0Span6p0Region3Part0_13_valid⟩,leaf_Hlawka320_advB0Span6p0Region3Part0_14_valid⟩,leaf_Hlawka320_advB0Span6p0Region3Part0_15_valid⟩⟩,⟨leaf_Hlawka320_advB0Span6p0Region3Part0_16_valid,leaf_Hlawka320_advB0Span6p0Region3Part0_17_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka320_advB0Span6p0Region3Part0 (p : ℝ) (hpa : (2049/640 : ℝ)≤p) (hpb : p≤(205/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (39735883/34150000 : ℝ) (98552237/42687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])  (hRegion : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).Contains X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]]) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka320_advB0Span6p0Region3Part0.orders model_Hlawka320_advB0Span6p0Region3Part0.signs := by
    simpa only [model_Hlawka320_advB0Span6p0Region3Part0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka320_advB0Span6p0Region3Part0.orders model_Hlawka320_advB0Span6p0Region3Part0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka320_advB0Span6p0Region3Part0.orders model_Hlawka320_advB0Span6p0Region3Part0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka320_advB0Span6p0Region3Part0.caps j).Valid (2049/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_0_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_1_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_2_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_3_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_4_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_5_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_6_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_7_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_8_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_9_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_10_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_11_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_12_valid
    · exact cap_Hlawka320_advB0Span6p0Region3Part0_13_valid
  have hExtra : model_Hlawka320_advB0Span6p0Region3Part0.extra.eval (chartPoint p X)≤model_Hlawka320_advB0Span6p0Region3Part0.extra.bound := by
    simp only [model_Hlawka320_advB0Span6p0Region3Part0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka320_advB0Span6p0Region3Part0.signs i (model_Hlawka320_advB0Span6p0Region3Part0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka320_advB0Span6p0Region3Part0 p (2049/640 : ℝ) (205/64:ℚ) (205/141:ℚ) supportGridAdverse375BLower320B0Span6N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span6N128,support_Hlawka320_advB0Span6p0Region3Part0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_Hlawka320_advB0Span6p0Region3Part0] using hRegion) tree_Hlawka320_advB0Span6p0Region3Part0 valid_Hlawka320_advB0Span6p0Region3Part0

end HlawkaSchatten.DiagonalCutoff4
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2049/640 : ℝ)≤p) (hb : p≤(205/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (39735883/34150000 : ℝ) (98552237/42687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]]) (hRegion : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).Contains X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]]) : False := by
  exact middlePrimal_replay_Hlawka320_advB0Span6p0Region3Part0 p ha hb X hFrame hRegion
#print axioms solution
