-- Prove2me | solution 1 for Hlawka350.advB0Span2p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:51:18.675915+00:00
-- url     : https://prove2.me/submissions/5fc063de-99e7-4825-bf7c-966443d4e7cb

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
private def cap_adv350B0Span2_19_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_0_valid : cap_adv350B0Span2_19_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_1_valid : cap_adv350B0Span2_19_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_2_valid : cap_adv350B0Span2_19_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_3_valid : cap_adv350B0Span2_19_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_4_valid : cap_adv350B0Span2_19_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_5_valid : cap_adv350B0Span2_19_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_19_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_19_6_valid : cap_adv350B0Span2_19_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_19_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_19 : ChartReplay 64 33 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 61716558427741906927684191582839056781456791351190827922310950846403965672538853764688180477130690450219863287782854006338490074331868030951279952449834446362859677856292933855137783437000027577997099136449672439542936385056681306147563689859657114204001679761706467068101845866754224914682446148739606192695012566523536910693337917396557622709472243036769037813260500264668087069939388630103777925910155036225480686247716103194313365843127586864953682105081400463921259719524052620694220910678413632337487765328047732402095243258048648911058639987994228800933378084088268298207331317000154191325078567118208290303198903765100134727472594713602059514859962073662146036760513310662408913796846755162222494731085724384490503738927074700328255934951775499933273672620054294928429481514207177284989623861601295090325896352604131370779642922633249073968967594 j.val
  caps := ![cap_adv350B0Span2_19_0,cap_adv350B0Span2_19_1,cap_adv350B0Span2_19_2,cap_adv350B0Span2_19_3,cap_adv350B0Span2_19_4,cap_adv350B0Span2_19_5,cap_adv350B0Span2_19_6]
  extra := asRow 0 0

private def leaf_adv350B0Span2_19_0 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 4027138487546630830970043743210205100326468304181878355339211230740881545739293430846025069925389314288536345632462361881366225273017824504044287135997360570414232200238476196126517841479305821824257992813789656759777508239590737929834987580031104 (-1159581481829491467/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_1 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3967593274942602284368886867009775430501621716092508708998506550349001891242462304028152530705561536586910379589366288791117715043167293267328750427128325506485114499435435139083364424221573691730399516432168322069945128630819464565375179314286722 (-571217966561536953/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_2 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3703031962191748866758990848354741710850847955926718061477444799119462533043477882464073142387228923142041038433788305276681108644563140827985069066944035894161136931214393106479559028288130248897002973233200001603537140114777623973120818038206592 (-533128838480850483/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_3 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3409289464762760614610352885660686108281865855966958088017741265102582122556060391307161810550795569427812032561168569881570287424937147267047725784376387665491908912606176776785221040644670393262487549988683881008364557495613702804809810186408066 (-981676936055570937/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_4 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3781915380387590141372102507613374801823090852106918740175744821270567126931222360934050680274767587030407519187757859966499384133616106105148570491924486570576656609479915911504574939488559741346676958924120810131260266865938511464483780725870722 (-8824937781051711327/1953125000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_5 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3869325235523231824683571962140313440303120526476709209718866814842915109766999846607993502787363302322861836026515565738010471205470876600165156829576911780513577346100248929757536970457920943325784628529775618105571358957618093444792975648403586 (-11444561913427821669/2500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_6 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3930981083070718283283739338854878325408014223012562574087700043692442368509342503154614195297390753121742449933743312204123259692591920228188970445776592755489859169652678920279739780079046124570472843491554218896805150736803756358455927990440066 (-2263787506313092389/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_19_7 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 4011264966625983870728119512695329531118846518002226281460164426277519304416399025786084074952194273813939876779611506011135656154418346628149591241268475339342387196259628057014407365308744113010665729481147015547038203747574224900437231882084482 (-1155010833563709927/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_19 : ChartTree 33 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.leaf leaf_adv350B0Span2_19_0)
                (.leaf leaf_adv350B0Span2_19_1))
              (.leaf leaf_adv350B0Span2_19_2))
            (.leaf leaf_adv350B0Span2_19_3))
          (.leaf leaf_adv350B0Span2_19_4))
        (.leaf leaf_adv350B0Span2_19_5))
      (.leaf leaf_adv350B0Span2_19_6))
    (.leaf leaf_adv350B0Span2_19_7)

private theorem support_adv350B0Span2_19 : ∀ j, ((model_adv350B0Span2_19.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_19_0_valid : leaf_adv350B0Span2_19_0.Valid model_adv350B0Span2_19 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) leaf_adv350B0Span2_19_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_1_valid : leaf_adv350B0Span2_19_1.Valid model_adv350B0Span2_19 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv350B0Span2_19_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_2_valid : leaf_adv350B0Span2_19_2.Valid model_adv350B0Span2_19 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_19_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_3_valid : leaf_adv350B0Span2_19_3.Valid model_adv350B0Span2_19 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_19_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_4_valid : leaf_adv350B0Span2_19_4.Valid model_adv350B0Span2_19 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_19_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_5_valid : leaf_adv350B0Span2_19_5.Valid model_adv350B0Span2_19 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_19_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_6_valid : leaf_adv350B0Span2_19_6.Valid model_adv350B0Span2_19 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_19_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_19_7_valid : leaf_adv350B0Span2_19_7.Valid model_adv350B0Span2_19 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_19) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_19_7 (by decide +kernel)

private theorem valid_adv350B0Span2_19 : tree_adv350B0Span2_19.Valid model_adv350B0Span2_19 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_19_0_valid,leaf_adv350B0Span2_19_1_valid⟩,leaf_adv350B0Span2_19_2_valid⟩,leaf_adv350B0Span2_19_3_valid⟩,leaf_adv350B0Span2_19_4_valid⟩,leaf_adv350B0Span2_19_5_valid⟩,leaf_adv350B0Span2_19_6_valid⟩,leaf_adv350B0Span2_19_7_valid⟩

theorem middlePrimal_replay_adv350B0Span2_19 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_19.orders model_adv350B0Span2_19.signs := by
    simpa only [model_adv350B0Span2_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_19.orders model_adv350B0Span2_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_19.orders model_adv350B0Span2_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_19.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_19_0_valid
    · exact cap_adv350B0Span2_19_1_valid
    · exact cap_adv350B0Span2_19_2_valid
    · exact cap_adv350B0Span2_19_3_valid
    · exact cap_adv350B0Span2_19_4_valid
    · exact cap_adv350B0Span2_19_5_valid
    · exact cap_adv350B0Span2_19_6_valid
  have hExtra : model_adv350B0Span2_19.extra.eval (chartPoint p X)≤model_adv350B0Span2_19.extra.bound := by
    simp only [model_adv350B0Span2_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_19.signs i (model_adv350B0Span2_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_19 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_19 valid_adv350B0Span2_19
private def model_adv350B0Span2_20 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 107395262112339977398544265761543387405161499247350193485532632703121727883473215938457684749640905653186255656141920310192230572953082756995023919703005585924559723522056348789699386537848831456904341595990862663728894864620275731916987901835912100404107750241704814285714503582974931075821503040701430546603676192368694091411978265977853435132946507708366117995722534563270535499127886292796487805702827601717830471961075721445088625385265195884824941978184728148370887785157368568808730537 j.val
  caps := ![cap_adv350B0Span2_19_5,cap_adv350B0Span2_19_0,cap_adv350B0Span2_19_3,cap_adv350B0Span2_19_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_20_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4020930253546443798716249866545392861188963222307914433262573164767780960017477383158462776140647323693572178768720191062840588648162382462111281247935216064592641916661076098747553519614671745469227576693338093369037454297075563036116937432289410 (-23155877409339009/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_20_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3867954020867745423862165140848082293953800265850186138523108257839407596660600032127808415164534459510809460331972519343681744064516103156738432793197649170844281412176302472712881768227325951826711198478373396278143887690180149537475707517632768 (-2227491257141972511/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_20_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3686102915423921825917147702806618596301005977541370841472420219564898341685294112474704048353174799116073010732211968106611660163816139278260306651277358676294915350154864417896889867693387893551456330669989546487356256689746214570427203265765510 (-2122766193225103389/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_20 : ChartTree 19 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B0Span2_20_0)
      (.leaf leaf_adv350B0Span2_20_1))
    (.leaf leaf_adv350B0Span2_20_2)

private theorem support_adv350B0Span2_20 : ∀ j, ((model_adv350B0Span2_20.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_20_0_valid : leaf_adv350B0Span2_20_0.Valid model_adv350B0Span2_20 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_20) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_20_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_20_1_valid : leaf_adv350B0Span2_20_1.Valid model_adv350B0Span2_20 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_20) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_20_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_20_2_valid : leaf_adv350B0Span2_20_2.Valid model_adv350B0Span2_20 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_20) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_20_2 (by decide +kernel)

private theorem valid_adv350B0Span2_20 : tree_adv350B0Span2_20.Valid model_adv350B0Span2_20 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_20_0_valid,leaf_adv350B0Span2_20_1_valid⟩,leaf_adv350B0Span2_20_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_20 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_20.orders model_adv350B0Span2_20.signs := by
    simpa only [model_adv350B0Span2_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_20.orders model_adv350B0Span2_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_20.orders model_adv350B0Span2_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_20.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_19_5_valid
    · exact cap_adv350B0Span2_19_0_valid
    · exact cap_adv350B0Span2_19_3_valid
    · exact cap_adv350B0Span2_19_4_valid
  have hExtra : model_adv350B0Span2_20.extra.eval (chartPoint p X)≤model_adv350B0Span2_20.extra.bound := by
    simp only [model_adv350B0Span2_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_20.signs i (model_adv350B0Span2_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_20 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_20 valid_adv350B0Span2_20
private def cap_adv350B0Span2_21_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_21_2_valid : cap_adv350B0Span2_21_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_21_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_21_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_21_5_valid : cap_adv350B0Span2_21_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_21_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_21 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 25943033498457245750356273858621243003501737050847911973427083766747938345521323568524413867663082811999927865974455041207471557529972462559574403849620739093838116638670775583558016540432197863102334185621109307798789261056335578641097130205111689804811401050115837447402094546746503419005526231981249135003115453399263019806852683844257540018472493986692303693892160342824265182745151587335684650854699929886543614956003314561117610776664 j.val
  caps := ![cap_adv350B0Span2_19_5,cap_adv350B0Span2_19_0,cap_adv350B0Span2_21_2,cap_adv350B0Span2_19_3,cap_adv350B0Span2_19_4,cap_adv350B0Span2_21_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_21_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4026631978919045814446958992471856852806820126701288207050984345841822986971220429074808275313996942386106221147914045162606890680600463360370138217570693854289250638559976938752436672731754023100779555569904445345783753316730218365008802038640768 (-1159435630479018837/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_21_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3871411490538919007479391548558723664114235152646054479726185616882783995489317682503119379542943741116128098147955437162005967787032659388967792346475501348407638599902316376633343436903562817072550300039431361566041037190905253932510233807925378 (-2229482360614662363/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_21_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3668402176220146807828203821996064977712222374411075503687918734014275634788911268059759947686098990559995506422409348167405510232842801343482040504500614167897838304046818465754255600663851445339462478077051503376693270394707560100466601476198530 (-1056286300951487601/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_21_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3756677883448669675694743205217411996479375993090243538949274924107363951895138915528783020514845820006940889033969066919936355465633371642413648351653037750829355756355411962199636842516016708077583078969519912536840588421196250625695141226770560 (-2163409129152032463/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_21 : ChartTree 17 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B0Span2_21_0)
        (.leaf leaf_adv350B0Span2_21_1))
      (.leaf leaf_adv350B0Span2_21_2))
    (.leaf leaf_adv350B0Span2_21_3)

private theorem support_adv350B0Span2_21 : ∀ j, ((model_adv350B0Span2_21.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_21_0_valid : leaf_adv350B0Span2_21_0.Valid model_adv350B0Span2_21 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_21_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_21_1_valid : leaf_adv350B0Span2_21_1.Valid model_adv350B0Span2_21 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_21_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_21_2_valid : leaf_adv350B0Span2_21_2.Valid model_adv350B0Span2_21 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_21) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_21_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_21_3_valid : leaf_adv350B0Span2_21_3.Valid model_adv350B0Span2_21 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_21) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B0Span2_21_3 (by decide +kernel)

private theorem valid_adv350B0Span2_21 : tree_adv350B0Span2_21.Valid model_adv350B0Span2_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B0Span2_21_0_valid,leaf_adv350B0Span2_21_1_valid⟩,leaf_adv350B0Span2_21_2_valid⟩,leaf_adv350B0Span2_21_3_valid⟩

theorem middlePrimal_replay_adv350B0Span2_21 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_21.orders model_adv350B0Span2_21.signs := by
    simpa only [model_adv350B0Span2_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_21.orders model_adv350B0Span2_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_21.orders model_adv350B0Span2_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_21.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_19_5_valid
    · exact cap_adv350B0Span2_19_0_valid
    · exact cap_adv350B0Span2_21_2_valid
    · exact cap_adv350B0Span2_19_3_valid
    · exact cap_adv350B0Span2_19_4_valid
    · exact cap_adv350B0Span2_21_5_valid
  have hExtra : model_adv350B0Span2_21.extra.eval (chartPoint p X)≤model_adv350B0Span2_21.extra.bound := by
    simp only [model_adv350B0Span2_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_21.signs i (model_adv350B0Span2_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_21 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_21 valid_adv350B0Span2_21
private def cap_adv350B0Span2_22_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_22_1_valid : cap_adv350B0Span2_22_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_22_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_22_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_22_6_valid : cap_adv350B0Span2_22_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_22_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_22 : ChartReplay 64 79 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 56325606719557242816265100664979810528696168300815194808463317135102329552143854921112275953736511511606980584965584467116219510915315637563300562918673195414168114523757401013241660184106213092548452763146549608753975867719284329146786213314137990226405534268458827085427691485933549300407994983341906113614921972982746530954591521124354176246764048655743445614136898208550970102485140339455274805729938758790074289569267887182659889458986192747315440872876462245626434210334114603944301537329962653470169946708276796135033879970340301099467258671765801718076078415083280919163809858656700723353881483847540153522410290265123583883882022471617127790830510977511530875283735669997971226870574042477485066154433149520529245611073770925919815563948815786687734175136774407578892127403896841935344157765952576084378873933876152961408070451752104510836764677440318277589920245912279544662518980444854550895199232152851260110077763308198372932730987103595616265969835197902803465315136027395043445882545384732393452407809045299290999469449576515259880482747147549391928639017155275103599480724374272645846768485143007067555227096335616515386256832365314003915770754995774078100067850068936494351607448422515409861186855657155166754960446389771386650959663459385915161028285003676520194785188747521111855537870252971908800529827133349146150074256836779392556018244712185560119879503790069082546894356003091756159911839564748137696704410139627396950801683847053132802618786835535218628120615545708638082544150338749016744328387268014437349610006457400684166767270957336811005247869778421619271687968601293108614347708855081648281543291360690057247437704900979876054738490685428109671250966783509857714777676525461981033748687279611414362896904409946171216308647963964303030572944283935610046946438452233401434245816815469634760278074134286449202818993621663125910110663357312869373518176959658559451348342964148128910938969752233663444392064160561208666302276283347716785753633088133127023193868046540496885505704634334657474093363957573886138049621931 j.val
  caps := ![cap_adv350B0Span2_19_0,cap_adv350B0Span2_22_1,cap_adv350B0Span2_21_2,cap_adv350B0Span2_19_3,cap_adv350B0Span2_19_6,cap_adv350B0Span2_19_4,cap_adv350B0Span2_22_6,cap_adv350B0Span2_19_5,cap_adv350B0Span2_21_5]
  extra := asRow 0 0

private def leaf_adv350B0Span2_22_0 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 4026910993647972071475491257220983851415571062508706025048759369972657531495747757401658821504183157759275721823778054614142964803799733388083564795207696913009593791062543252251523499680980407669040383084245018166271665820033338240887950714962176 (-1159515963976236567/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_1 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3736215336016975453843522502008454475063587170495816692423264954750514362543122357903301217110621722318954162608543388323903160504501826166087569278998972592169793718399303028778727187209531732282740072378164298858400480525161777398394554869276802 (-1075812577039895187/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_2 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3874356200318977074405142688747851458004358747435284858584339126948778315289108325666341690894519896230498178276152679463729698160944991406963543770476328778903710384016363366401566790948193631792823471205744381924359081907112342689884099377258754 (-223117816440112168449/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_3 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3900785266227666850065616585894967772086176303181981903676459602240402685989794992481424734097885658901801053893401745443668226622016008212892060243068036185972133658297489879360805094761465966732451349114772454561044556836285300734850701341065474 (-1123199117575651401/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_4 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3882366308938062167994307466695025224571206018508603031001646729339878748136453995750452324741170250525648986796260517882032338207704093533391946630677952845246967286451613515323702892819173143842847682512088087494230879296177868244502191816147202 (-22357910480428851/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_5 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3895007197299193873033715059536887797083624232449751003387448495051538006233119438188099079186688655579856337227255074069196407384741777557982382455057308307708394577096558778030310408866536909898996837118788668452201169690193438546434688404492416 (-2243070742647095739/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_6 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 4003944033764241292556144625488070947800841411692969875466374373076011532644486883266583560149029057447288123760477568439734472128254221716239751176635257442662194576822756650368972714455031975666978429389612032225248975510108230356949168247636230 (-28822571212521362451/6250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_7 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3902872120322776257354289427545317210500333292226683823551459270891022227136941456899789257438586320958793893548394409842479131012053299489916533945042268766107166277751243087614671464607418101432057189737590416253901134766245437573601129571385602 (-2247600032004141087/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_8 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3868124550127480288331967907637631662789879258199524089120233950600493807686528787834508596905835627846384108349475208051994542912321382293185172710106651847433290709959932789236795268672841346017140649147282727356742437302603446390968532006437120 (-2227589467662862793499/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_9 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3855030731676608828133730730436548701725538969552436521563740525605952412001298574169439579696421452249305496185857178766898578046470812792074811604475610793810805849402683578096584137662637413460558978740120647148488698052333255804363890649792641 (-11100244731534494481/2500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_10 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3906592690047803436343719853025680370155671721693100213626423175086441945992118170814628094675646201111950918427798250785543053224043062891758676164144403189358136677465643694679645082044690217737458747376880996933777518255062953550936807732109576 (-1124871301078634990967/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_11 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3874890995914038739611918281788869086472454378688472458053857437134064982016718940498485079939559333384219136654204937806276400167089142622179628444131648255603257798958854110895872665359955470731267497159529015919574676122000097610496525156753539 (-55787152795963893159/12500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_22_12 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2354187635578891799384758891535077471244555190606877034776065748313295818487836930164610782602530785893739347661851932995208922821313561425052847495059659495455962040733966765426149183636107064534062317536228387072085807876423237911033667063480582 (-1152695340419179818429/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_22 : ChartTree 79 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B0Span2_22_0)
              (.leaf leaf_adv350B0Span2_22_1))
            (.leaf leaf_adv350B0Span2_22_2))
          (.leaf leaf_adv350B0Span2_22_3))
        (.leaf leaf_adv350B0Span2_22_4))
      (.split 0 true
        (.leaf leaf_adv350B0Span2_22_5)
        (.leaf leaf_adv350B0Span2_22_6)))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B0Span2_22_7)
        (.split 0 true
          (.leaf leaf_adv350B0Span2_22_8)
          (.leaf leaf_adv350B0Span2_22_9)))
      (.split 2 false
        (.leaf leaf_adv350B0Span2_22_10)
        (.split 0 true
          (.leaf leaf_adv350B0Span2_22_11)
          (.leaf leaf_adv350B0Span2_22_12))))

private theorem support_adv350B0Span2_22 : ∀ j, ((model_adv350B0Span2_22.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_22_0_valid : leaf_adv350B0Span2_22_0.Valid model_adv350B0Span2_22 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B0Span2_22_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_1_valid : leaf_adv350B0Span2_22_1.Valid model_adv350B0Span2_22 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_22_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_2_valid : leaf_adv350B0Span2_22_2.Valid model_adv350B0Span2_22 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_22_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_3_valid : leaf_adv350B0Span2_22_3.Valid model_adv350B0Span2_22 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_22_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_4_valid : leaf_adv350B0Span2_22_4.Valid model_adv350B0Span2_22 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B0Span2_22_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_5_valid : leaf_adv350B0Span2_22_5.Valid model_adv350B0Span2_22 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_22_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_6_valid : leaf_adv350B0Span2_22_6.Valid model_adv350B0Span2_22 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350B0Span2_22_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_7_valid : leaf_adv350B0Span2_22_7.Valid model_adv350B0Span2_22 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B0Span2_22_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_8_valid : leaf_adv350B0Span2_22_8.Valid model_adv350B0Span2_22 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_adv350B0Span2_22_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_9_valid : leaf_adv350B0Span2_22_9.Valid model_adv350B0Span2_22 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_adv350B0Span2_22_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_10_valid : leaf_adv350B0Span2_22_10.Valid model_adv350B0Span2_22 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_adv350B0Span2_22_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_11_valid : leaf_adv350B0Span2_22_11.Valid model_adv350B0Span2_22 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv350B0Span2_22_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_22_12_valid : leaf_adv350B0Span2_22_12.Valid model_adv350B0Span2_22 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv350B0Span2_22_12 (by decide +kernel)

private theorem valid_adv350B0Span2_22 : tree_adv350B0Span2_22.Valid model_adv350B0Span2_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_22_0_valid,leaf_adv350B0Span2_22_1_valid⟩,leaf_adv350B0Span2_22_2_valid⟩,leaf_adv350B0Span2_22_3_valid⟩,leaf_adv350B0Span2_22_4_valid⟩,⟨leaf_adv350B0Span2_22_5_valid,leaf_adv350B0Span2_22_6_valid⟩⟩,⟨⟨leaf_adv350B0Span2_22_7_valid,⟨leaf_adv350B0Span2_22_8_valid,leaf_adv350B0Span2_22_9_valid⟩⟩,⟨leaf_adv350B0Span2_22_10_valid,⟨leaf_adv350B0Span2_22_11_valid,leaf_adv350B0Span2_22_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_22 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_22.orders model_adv350B0Span2_22.signs := by
    simpa only [model_adv350B0Span2_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_22.orders model_adv350B0Span2_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_22.orders model_adv350B0Span2_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_22.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_19_0_valid
    · exact cap_adv350B0Span2_22_1_valid
    · exact cap_adv350B0Span2_21_2_valid
    · exact cap_adv350B0Span2_19_3_valid
    · exact cap_adv350B0Span2_19_6_valid
    · exact cap_adv350B0Span2_19_4_valid
    · exact cap_adv350B0Span2_22_6_valid
    · exact cap_adv350B0Span2_19_5_valid
    · exact cap_adv350B0Span2_21_5_valid
  have hExtra : model_adv350B0Span2_22.extra.eval (chartPoint p X)≤model_adv350B0Span2_22.extra.bound := by
    simp only [model_adv350B0Span2_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_22.signs i (model_adv350B0Span2_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_22 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_22 valid_adv350B0Span2_22
private def model_adv350B0Span2_23 : ChartReplay 64 26 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 6630113710574130339213548294839823698226333087084177627478615756912313262627683577400030219332919797181127589180310303989273471263875034223833500497663319120667733876832115905139629047297108652349743038188959493111911035152563752679089562428017842344381012411075742002033865026125051268130043582147810691041971162110046725198940731979384733624881174674962450051955573752784054623693160416636895537154499481134487162509598059317350619551926325070623181631099921591868143319364774264634001505900334049890802489269672520555949485944451063444245518985553907780790047327586160714935352909211235018800061254980643824776456802608205648525479276281356220355972531863102606946332587 j.val
  caps := ![cap_adv350B0Span2_19_0,cap_adv350B0Span2_22_1,cap_adv350B0Span2_21_2,cap_adv350B0Span2_19_3,cap_adv350B0Span2_21_5,cap_adv350B0Span2_19_6,cap_adv350B0Span2_19_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_23_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 4025920324659924363111394686377669408873772179002010957515389544963045938927496151472715904555302498559137326482600723733261620675469287531697409212955296874973197990526201293434328998604166840356335593386987726697154473035923728283999599615639808 (-2318461473621746361/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_23_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3688653665366881221689647135501321315666874368816621774037224895151064120706431097299144423228472076927433293563011463289956733232860218601283678715783876608226118016518660807737632792837223450816084014228149430815578164143903756297109928379527298 (-424847028420415461/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_23_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3883777714008665653046112419609220634933726513697452240660715065587008491036254486806865765451300736301675669476133940960056587954955801809857045967739837066734189628906927804687220857795990061782329444257141903531315923544132943255547615042961666 (-2236603876058056689/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_23_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3848274183723973170698813565469269821144859460723883054469437751531108683390515601309514817487455676215332379818516961652364406110126156954217841130149861546022938876442024959026013871741362842977972268059843702022282086837506796652563205053280384 (-2216157953267677839/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_23_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3866215466339029297743294606421640467871396208323317364948696380895875424656785732007122827282114533065105471163672761031392912180407401778029666518231769057595137922219404970943981129997260754601305169944467077566192178592913982878379328566268038 (-2226490035577974339/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_23 : ChartTree 26 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_23_0)
          (.leaf leaf_adv350B0Span2_23_1))
        (.leaf leaf_adv350B0Span2_23_2))
      (.leaf leaf_adv350B0Span2_23_3))
    (.leaf leaf_adv350B0Span2_23_4)

private theorem support_adv350B0Span2_23 : ∀ j, ((model_adv350B0Span2_23.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_23_0_valid : leaf_adv350B0Span2_23_0.Valid model_adv350B0Span2_23 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B0Span2_23_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_23_1_valid : leaf_adv350B0Span2_23_1.Valid model_adv350B0Span2_23 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_23_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_23_2_valid : leaf_adv350B0Span2_23_2.Valid model_adv350B0Span2_23 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_23_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_23_3_valid : leaf_adv350B0Span2_23_3.Valid model_adv350B0Span2_23 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_23) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv350B0Span2_23_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_23_4_valid : leaf_adv350B0Span2_23_4.Valid model_adv350B0Span2_23 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_23) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_23_4 (by decide +kernel)

private theorem valid_adv350B0Span2_23 : tree_adv350B0Span2_23.Valid model_adv350B0Span2_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_23_0_valid,leaf_adv350B0Span2_23_1_valid⟩,leaf_adv350B0Span2_23_2_valid⟩,leaf_adv350B0Span2_23_3_valid⟩,leaf_adv350B0Span2_23_4_valid⟩

theorem middlePrimal_replay_adv350B0Span2_23 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_23.orders model_adv350B0Span2_23.signs := by
    simpa only [model_adv350B0Span2_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_23.orders model_adv350B0Span2_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_23.orders model_adv350B0Span2_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_23.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_19_0_valid
    · exact cap_adv350B0Span2_22_1_valid
    · exact cap_adv350B0Span2_21_2_valid
    · exact cap_adv350B0Span2_19_3_valid
    · exact cap_adv350B0Span2_21_5_valid
    · exact cap_adv350B0Span2_19_6_valid
    · exact cap_adv350B0Span2_19_4_valid
  have hExtra : model_adv350B0Span2_23.extra.eval (chartPoint p X)≤model_adv350B0Span2_23.extra.bound := by
    simp only [model_adv350B0Span2_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_23.signs i (model_adv350B0Span2_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_23 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_23 valid_adv350B0Span2_23
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_19 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_20 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_21 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_22 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_23 p ha hb X h

#print axioms solution
