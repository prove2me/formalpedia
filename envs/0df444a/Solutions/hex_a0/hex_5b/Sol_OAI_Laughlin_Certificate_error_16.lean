-- Prove2me | solution 1 for OAI.Laughlin.Certificate.error_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-28T08:52:06.27849+00:00
-- url     : https://prove2.me/submissions/cde908a5-70af-4e40-a1fe-52022663cb11

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000
import Theorems.hex_59.hex_87.Thm_OAI_Laughlin_Certificate_source_error_16_11_1
import Theorems.hex_12.hex_71.Thm_OAI_Laughlin_Certificate_source_error_16_11_11
import Theorems.hex_e6.hex_52.Thm_OAI_Laughlin_Certificate_source_error_16_11_13
import Theorems.hex_3d.hex_4f.Thm_OAI_Laughlin_Certificate_source_error_16_11_15
import Theorems.hex_3b.hex_b8.Thm_OAI_Laughlin_Certificate_source_error_16_11_3
import Theorems.hex_32.hex_d3.Thm_OAI_Laughlin_Certificate_source_error_16_11_5
import Theorems.hex_76.hex_50.Thm_OAI_Laughlin_Certificate_source_error_16_11_7
import Theorems.hex_2e.hex_b1.Thm_OAI_Laughlin_Certificate_source_error_16_11_9
import Theorems.hex_a8.hex_1c.Thm_OAI_Laughlin_Certificate_source_error_16_13_1
import Theorems.hex_d1.hex_a2.Thm_OAI_Laughlin_Certificate_source_error_16_13_11
import Theorems.hex_8b.hex_57.Thm_OAI_Laughlin_Certificate_source_error_16_13_13
import Theorems.hex_58.hex_f3.Thm_OAI_Laughlin_Certificate_source_error_16_13_15
import Theorems.hex_12.hex_b6.Thm_OAI_Laughlin_Certificate_source_error_16_13_3
import Theorems.hex_0a.hex_74.Thm_OAI_Laughlin_Certificate_source_error_16_13_5
import Theorems.hex_ad.hex_d3.Thm_OAI_Laughlin_Certificate_source_error_16_13_7
import Theorems.hex_98.hex_58.Thm_OAI_Laughlin_Certificate_source_error_16_13_9
import Theorems.hex_af.hex_6e.Thm_OAI_Laughlin_Certificate_source_error_16_15_1
import Theorems.hex_f7.hex_64.Thm_OAI_Laughlin_Certificate_source_error_16_15_11
import Theorems.hex_f6.hex_b6.Thm_OAI_Laughlin_Certificate_source_error_16_15_13
import Theorems.hex_3d.hex_5c.Thm_OAI_Laughlin_Certificate_source_error_16_15_15
import Theorems.hex_7a.hex_ab.Thm_OAI_Laughlin_Certificate_source_error_16_15_3
import Theorems.hex_60.hex_52.Thm_OAI_Laughlin_Certificate_source_error_16_15_5
import Theorems.hex_a0.hex_27.Thm_OAI_Laughlin_Certificate_source_error_16_15_7
import Theorems.hex_a0.hex_2b.Thm_OAI_Laughlin_Certificate_source_error_16_15_9
import Theorems.hex_1c.hex_7a.Thm_OAI_Laughlin_Certificate_source_error_16_1_13
import Theorems.hex_cc.hex_80.Thm_OAI_Laughlin_Certificate_source_error_16_3_1
import Theorems.hex_9c.hex_84.Thm_OAI_Laughlin_Certificate_source_error_16_3_13
import Theorems.hex_58.hex_a2.Thm_OAI_Laughlin_Certificate_source_error_16_3_15
import Theorems.hex_82.hex_e5.Thm_OAI_Laughlin_Certificate_source_error_16_5_1
import Theorems.hex_05.hex_0c.Thm_OAI_Laughlin_Certificate_source_error_16_5_3
import Theorems.hex_c7.hex_52.Thm_OAI_Laughlin_Certificate_source_error_16_7_1
import Theorems.hex_dd.hex_84.Thm_OAI_Laughlin_Certificate_source_error_16_7_13
import Theorems.hex_81.hex_20.Thm_OAI_Laughlin_Certificate_source_error_16_7_3
import Theorems.hex_9c.hex_d7.Thm_OAI_Laughlin_Certificate_source_error_16_7_5
import Theorems.hex_5b.hex_2b.Thm_OAI_Laughlin_Certificate_source_error_16_9_1
import Theorems.hex_dd.hex_41.Thm_OAI_Laughlin_Certificate_source_error_16_9_3
import Theorems.hex_1b.hex_ea.Thm_OAI_Laughlin_Certificate_source_error_16_9_5
import Theorems.hex_ed.hex_e7.Thm_OAI_Laughlin_Certificate_source_error_16_9_7

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0101Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_1_0 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[0]!) =
    (65583359626505227507534408735367382368383788287072003319398400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_1 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[1]!) =
    (37673183488157790545570900880547852499778990250755568435200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_2 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[2]!) =
    (-10938960608096071501254407802235072124245686631316690514739200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_3 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[3]!) =
    (-1445200348084102586006242319515630528690614758313338653900800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_4 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[4]!) =
    (722785476631464672535406962479541456809970041305612754616320000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_5 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[5]!) =
    (-2900361420155576754210707873245197032834067195580372494581760000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_1_6 : RowCompute.yRowIntegralFast 16 1 1 (RowCompute.rows[6]!) =
    (-1358559009748675917352519773144422697405586859291366066749440000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0103Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_3_0 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[0]!) =
    (4478490651585797341580655486661829762564071613141483897487360000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_1 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[1]!) =
    (-1116883927295055124089468283502076526603334196000089702400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_2 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[2]!) =
    (-774541291659841695508032383821986664991532104944583536803840000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_3 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[3]!) =
    (-199343397074368158777515785317804391548246121791974497320960000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_4 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[4]!) =
    (-33589713208486288528809293569765077905513663549050800046080000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_5 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[5]!) =
    (201364142377769596177206961045695479906037776083348598292480000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_3_6 : RowCompute.yRowIntegralFast 16 1 3 (RowCompute.rows[6]!) =
    (-262747361319108885740061880524705992209338389021561066618880000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0105Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_5_0 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[0]!) =
    (-1532070525851136074425261304474170125844163893187576227430400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_1 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[1]!) =
    (-582854394387165403659616730926949431262326219676948889600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_2 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[2]!) =
    (409416914204110762194904851113481031065876309801312662323200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_3 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[3]!) =
    (-13695660658191441372740192029516736855007520763891888947200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_4 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[4]!) =
    (-71074403952737507115112780433322842665651870111482091929600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_5 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[5]!) =
    (108957974207804156485405988715676137339259136219111070105600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_5_6 : RowCompute.yRowIntegralFast 16 1 5 (RowCompute.rows[6]!) =
    (32070203084598333996196382626664397318417447783913802956800000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0107Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_7_0 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[0]!) =
    (4585929014778771518064808604330174346185246325203376537600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_1 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[1]!) =
    (748016757807989406871419997149576911928041502610198364160000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_2 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[2]!) =
    (-153454806012772399437400932730600136428216227986737264066560000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_3 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[3]!) =
    (36030519777716287237852752062918219665711315362468939694080000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_4 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[4]!) =
    (49901449407937076489313405779885333430688855740515352576000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_5 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[5]!) =
    (-116291376913564538584148358329021350276825899075657982279680000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_7_6 : RowCompute.yRowIntegralFast 16 1 7 (RowCompute.rows[6]!) =
    (48412051836610429372549618412496498869698499071373821870080000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0109Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_9_0 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[0]!) =
    (-776079852677724669716610759069542188975101606514963765002240000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_1 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[1]!) =
    (-949227820332465740858734909107543505245107941452766248960000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_2 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[2]!) =
    (216450761650160056192084830827463624988369837632816225976320000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_3 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[3]!) =
    (44655327037446213959050821486195428127847095369827572776960000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_4 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[4]!) =
    (19961870942338724222338188486251985749825585455752837857280000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_5 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[5]!) =
    (23180375405986779210010757992134711187744295397621340569600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_9_6 : RowCompute.yRowIntegralFast 16 1 9 (RowCompute.rows[6]!) =
    (-8541788841288086562046115796031428661804862619065285345280000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0111Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_11_0 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[0]!) =
    (-463411651294989824626580631374502703982750955626839198924800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_1 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[1]!) =
    (-273159814712458720532017466244099005657551797388679577600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_2 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[2]!) =
    (180671924423608713881121826549889938284842982986174221516800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_3 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[3]!) =
    (120405338814100549057452304112775482518564820232286765056000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_4 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[4]!) =
    (-59832882901511925638619062676342002601183593585806965473280000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_5 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[5]!) =
    (130255415073098599360192478022494565460022704307815726448640000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_11_6 : RowCompute.yRowIntegralFast 16 1 11 (RowCompute.rows[6]!) =
    (-19300063491732303659423058679315118616838131457390899363840000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0115Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_1_15_0 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[0]!) =
    (-8120140250324738827861884223176180753259138981757969026252800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_1 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[1]!) =
    (-5266519112928504995434842073817253642879051816010933862400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_2 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[2]!) =
    (23597365867487151537323402182591683529874913742815416549376000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_3 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[3]!) =
    (-726318293682032967462105166592377121446672123893983792332800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_4 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[4]!) =
    (1035238130625388246143673764961283074223067430919321577062400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_5 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[5]!) =
    (2515632613890099515710100970244021115095198968648267359846400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_1_15_6 : RowCompute.yRowIntegralFast 16 1 15 (RowCompute.rows[6]!) =
    (-205588211784936890128467373841588211117944430969015081369600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0303Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_3_3_0 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[0]!) =
    (305822675608028473775971493260498037245667599171569680646144000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_1 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[1]!) =
    (-54932432591346290622516449054644222286234707454632919040000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_2 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[2]!) =
    (65898884871814845841296929807640414519627674822575342485504000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_3 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[3]!) =
    (114810339944620957430463521234869817064257365150725511839744000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_4 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[4]!) =
    (-10353114798226270262458998621627866859720868036835398385664000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_5 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[5]!) =
    (6281996180455545324864525830959167779525460299868499083264000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_3_6 : RowCompute.yRowIntegralFast 16 3 3 (RowCompute.rows[6]!) =
    (-74076196023883909109221608108809339657797036990694305038336000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0305Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_3_5_0 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[0]!) =
    (-104620494690568727047580612162766713372233498152421986140160000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_1 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[1]!) =
    (52223022215880306551607761542124042776319736240396042240000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_2 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[2]!) =
    (45982130653982731771744756182835208274704061986472827289600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_3 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[3]!) =
    (-14330424906366136245356818766956859702081319056432116531200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_4 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[4]!) =
    (10614786962781384737547529840030186246019558088739714498560000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_5 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[5]!) =
    (-23421857296511474688038983024125733432752794940848147005440000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_5_6 : RowCompute.yRowIntegralFast 16 3 5 (RowCompute.rows[6]!) =
    (11022376682385939551331698759986251473707395513806802124800000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0307Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_3_7_0 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[0]!) =
    (313159318743140982870018841284785953075198860867970007040000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_1 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[1]!) =
    (-3925828879833028694401163703272765991618836290540142592000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_2 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[2]!) =
    (-56115321645109060412746043639714745368617944737933716094976000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_3 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[3]!) =
    (-15381830954410337783753072337192828971194494217655156736000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_4 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[4]!) =
    (-4528907893377152802945950507852666436125653790806882910208000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_5 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[5]!) =
    (17796803243699180285507806114518696999516311848380643934208000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_7_6 : RowCompute.yRowIntegralFast 16 3 7 (RowCompute.rows[6]!) =
    (8285864039797409291035180662696960887736207390692364779520000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0309Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_3_9_0 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[0]!) =
    (-52996162210887979996148875782478839065227219857192775581696000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_1 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[1]!) =
    (-24901293871643813536316508195619507560525153115589050368000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_2 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[2]!) =
    (30930069363345553433753228755433388139719348734842386776064000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_3 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[3]!) =
    (13498583176165788848944265576915701861832760182364186869760000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_4 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[4]!) =
    (-5732277192510335893962795205190517762951063106774521348096000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_5 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[5]!) =
    (-2886912292817982824477346695510963591124139895998585503744000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_9_6 : RowCompute.yRowIntegralFast 16 3 9 (RowCompute.rows[6]!) =
    (1041784241561506886258778678245052336276846637298290262016000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0311Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_3_11_0 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[0]!) =
    (-31644989826379550572681792142422925587043709389134280785920000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_1 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[1]!) =
    (-2534738169631860475657826242409076359468922932224327680000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_2 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[2]!) =
    (34946346627973928950744492937647771361214348823451161067520000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_3 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[3]!) =
    (-3670622442432141659977261140436588313172427971674410844160000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_4 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[4]!) =
    (15928038097963700853032300859211848529035755477711349350400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_5 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[5]!) =
    (-18033597677571536994504664641473175413615138654174733926400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_3_11_6 : RowCompute.yRowIntegralFast 16 3 11 (RowCompute.rows[6]!) =
    (2034105814558323929465929346611961237585166098186989731840000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0505Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_5_0 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[0]!) =
    (35790177715036571679908246212982195043384992929145054822400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_1 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[1]!) =
    (97307082708246820463496229551079185111664392911663923200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_2 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[2]!) =
    (-12213050603693097434868153254341828373644397335354225459200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_3 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[3]!) =
    (4632715800740094137117471348131150354109568888243172147200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_4 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[4]!) =
    (295851972916161773740035826629312414334385002151883571200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_5 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[5]!) =
    (8750656982104236802630047821578322815815960532536734515200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_5_6 : RowCompute.yRowIntegralFast 16 5 5 (RowCompute.rows[6]!) =
    (-2788941782007039592742397915357993282749552419476288307200000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0507Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_7_0 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[0]!) =
    (-107130325698480704275689726834112204063382215868389785600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_1 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[1]!) =
    (-46402224270750496903724014184527122955947649305579356160000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_2 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[2]!) =
    (-2159386417093921360173718764601062331286131625798978764800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_3 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[3]!) =
    (1176388064597800723326086053932067998386688280065673789440000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_4 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[4]!) =
    (-2721924941098784385415396794089420334698040296576510853120000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_5 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[5]!) =
    (-3571092303554096724808363952579273929298177577573993676800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_7_6 : RowCompute.yRowIntegralFast 16 5 7 (RowCompute.rows[6]!) =
    (-1028248651012799368223213657000662158267659191934622105600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0509Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_9_0 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[0]!) =
    (18129737097425259735669139415853596795273075348743850557440000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_1 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[1]!) =
    (-66197186950716360752622984715325099707971903237075763200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_2 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[2]!) =
    (-3792510338249558937273412154891272647797546762467289333760000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_3 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[3]!) =
    (-4884595233734682648935207146616773320673370071608349163520000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_4 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[4]!) =
    (2868261098170347640342608621983014845176281416849413898240000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_5 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[5]!) =
    (-24414877554668277876601484719972588942528247755073126400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_9_6 : RowCompute.yRowIntegralFast 16 5 9 (RowCompute.rows[6]!) =
    (1111278385646496095240236055348846240406781944574739742720000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0511Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_11_0 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[0]!) =
    (10825601743008653785205654576162853910002399639470132428800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_1 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[1]!) =
    (10841898333122650430097522444763264798649048022751641600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_2 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[2]!) =
    (-3840835738165156247373570998549163177608399120861075865600000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_3 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[3]!) =
    (6624422600327108203534588541008215608720833022366475878400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_4 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[4]!) =
    (-2450883045825104860770279058268296048845699964809825484800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_5 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[5]!) =
    (3725019149963234191188645038841430205138408290734047232000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_11_6 : RowCompute.yRowIntegralFast 16 5 11 (RowCompute.rows[6]!) =
    (898417647595268106797618143354513001927506795114895769600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0513Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_13_0 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[0]!) =
    (47202409886144187495823973241472193408800448111803839283200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_1 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[1]!) =
    (86449270519440302941118005822492878956333700918993223680000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_2 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[2]!) =
    (32902498762923917594951516820372084167001127955464527544320000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_3 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[3]!) =
    (6880779950994603763683092470710208468016011749599446302720000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_4 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[4]!) =
    (1141803847115864983451793933873124705406981018325016903680000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_5 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[5]!) =
    (-17617256263003753402386668741862744689756146366941317038080000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_13_6 : RowCompute.yRowIntegralFast 16 5 13 (RowCompute.rows[6]!) =
    (-189041988431678671102270351312431022895514670406849003520000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0515Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_5_15_0 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[0]!) =
    (189691830582466428069739392905538100029165741015707733196800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_1 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[1]!) =
    (-850328721906425968212065728542219494306314469406828134400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_2 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[2]!) =
    (-424570150170983666571294416142352926038205219061650318950400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_3 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[3]!) =
    (148272321079907358793162182422178011825615939246047100928000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_4 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[4]!) =
    (64643935303118668746953235262017688992708855440107320115200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_5 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[5]!) =
    (231036328846138645950168188747556495167061476022538154803200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_5_15_6 : RowCompute.yRowIntegralFast 16 5 15 (RowCompute.rows[6]!) =
    (7898713945058377755019901526099729191167708704229923225600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0707Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_7_7_0 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[0]!) =
    (320671966919033994685282989393375406225744814564966400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_1 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[1]!) =
    (18518332687177906855696851165353958970424303260973137920000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_2 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[2]!) =
    (18080867458287587606462651531633564151646201509283488595968000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_3 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[3]!) =
    (4388435992502300349667388176937921892091093475489602338816000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_4 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[4]!) =
    (3720109723535979151539498296669439712749778897218419294208000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_5 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[5]!) =
    (-190233196565772295890541214111562534502886967027173425152000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_7_6 : RowCompute.yRowIntegralFast 16 7 7 (RowCompute.rows[6]!) =
    (-1057237221920924266473701382924557255659226823842171191296000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0709Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_7_9_0 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[0]!) =
    (-54267532716357500210262098386530163368373789891347087360000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_1 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[1]!) =
    (19673576652377435382731100362917881712976703474093785088000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_2 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[2]!) =
    (-7321187016834217613084944449838250781847788029913927254016000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_3 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[3]!) =
    (-4056878405418291263896112692577958317724412994475377295360000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_4 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[4]!) =
    (-2527141455211801940959917189068230796983661874700338855936000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_5 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[5]!) =
    (1562516015560420673534570010302206541763236380744485961728000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_9_6 : RowCompute.yRowIntegralFast 16 7 9 (RowCompute.rows[6]!) =
    (-584843051862660698959099952136792205760603510672977821696000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0711Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_7_11_0 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[0]!) =
    (-32404148698130386283623780273325176820266740562998067200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_1 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[1]!) =
    (-3866541524089973431788224959786080126277661649744691200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_2 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[2]!) =
    (-5348168351578906532870831963713141083962345960462729871360000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_3 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[3]!) =
    (-10129356704733666197383523655209158670508537601849546506240000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_4 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[4]!) =
    (-346320205716405817048621320128202978139085791596254330880000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_5 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[5]!) =
    (-2020578547476132564960374096718397706459059217950593515520000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_11_6 : RowCompute.yRowIntegralFast 16 7 11 (RowCompute.rows[6]!) =
    (-276970042765212898270684629484436360329101170294264954880000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0715Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_7_15_0 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[0]!) =
    (-567802366181122654280152201679406724878570609672663859200000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_1 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[1]!) =
    (248942377146891361723459403323497968702857233803142758400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_2 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[2]!) =
    (-817293571655532981799294461057599195833042230715053496074240000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_3 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[3]!) =
    (56129550199330581116223631212905277931176982762055459143680000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_4 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[4]!) =
    (3771893045380450745731935134317816085649063296314952908800000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_5 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[5]!) =
    (-75820091438074139179739842145238319369692720347431242301440000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_7_15_6 : RowCompute.yRowIntegralFast 16 7 15 (RowCompute.rows[6]!) =
    (-859611225582880664203104090371762977986743004013548011520000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0909Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_9_9_0 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[0]!) =
    (9183731073893658014411606134271564710241672872658535972864000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_1 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[1]!) =
    (93673343351920354320563428372270232622072890386519425024000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_2 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[2]!) =
    (3942845616271023575926773615761137276471564829673532686336000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_3 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[3]!) =
    (8819253338993066816627197016781134222860663554350644199424000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_4 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[4]!) =
    (2707005491129252797409913858525147961913034864755969359872000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_5 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[5]!) =
    (-2438524819158227047659108071377519855279795601147349172224000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_9_6 : RowCompute.yRowIntegralFast 16 9 9 (RowCompute.rows[6]!) =
    (-585457614779064273772464861280189454141350623662969978880000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0911Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_9_11_0 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[0]!) =
    (5483775886357735358927631028201228748835074038037773025280000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_1 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[1]!) =
    (-1913722241906057999650902687827042668551595251707412480000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_2 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[2]!) =
    (-1289957428529772033342676499759845298564213805581032488960000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_3 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[3]!) =
    (7173277026172451736195551205452711861288767005666029076480000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_4 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[4]!) =
    (-1259443803301257455426884490755349085281254729902414888960000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_5 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[5]!) =
    (781231434109612176593141440377040573083405822984192000000000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_11_6 : RowCompute.yRowIntegralFast 16 9 11 (RowCompute.rows[6]!) =
    (-838431553867421520387304420392403946779534381790621859840000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0913Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_9_13_0 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[0]!) =
    (23910674275338022114068272417365323737246255825140234321920000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_1 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[1]!) =
    (-60062163930635169960793609029079049715354467587948806144000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_2 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[2]!) =
    (-21155986608123064053046384719942125504773678394869920301056000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_3 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[3]!) =
    (-70126723989406834304519381571488106635753855227029538996224000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_4 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[4]!) =
    (1302208129811071879177202626727213900384945091747778658304000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_5 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[5]!) =
    (-14292493636373799522220307933510999504349561701353994059776000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_13_6 : RowCompute.yRowIntegralFast 16 9 13 (RowCompute.rows[6]!) =
    (234060898938954825033239233263312340889760416792416616448000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0915Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_16_9_15_0 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[0]!) =
    (96089576457861264331316142254218562433080434854021121966080000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_1 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[1]!) =
    (995579763619474426989181123009703335215440155464318320640000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_2 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[2]!) =
    (233172571869940175340506919173607993964311333684919035494400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_3 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[3]!) =
    (-240672187875223814040913348926493729487524648645774194769920000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_4 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[4]!) =
    (-61362620530474970835156736046461870976571607959090914918400000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_5 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[5]!) =
    (-66567569664128459431801501658791656984872868228421449154560000000 : ℤ) := by
  decide +kernel

theorem computeRow_16_9_15_6 : RowCompute.yRowIntegralFast 16 9 15 (RowCompute.rows[6]!) =
    (-9770642678106728715251457196755363131963074921795587932160000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
open scoped BigOperators Matrix

theorem Y_expand (D r s : ℕ) : Y D r s =
    -(yRow D r s (rows[0]!) + (yRow D r s (rows[1]!) +
      (yRow D r s (rows[2]!) + (yRow D r s (rows[3]!) +
        (yRow D r s (rows[4]!) + (yRow D r s (rows[5]!) +
          (yRow D r s (rows[6]!) + 0))))))) / (10^14 : ℚ) := by rfl

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_Integral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem yEntry_eq_integral (D r s t : ℕ) (e f : ℕ × ℕ × ℤ)
    (ht : t ≤ 16) (hT : e.1 + e.2.1 + (f.1 + f.2.1 - t) ≤ 24) :
    yEntry D r s t e f = (yEntryIntegral D r s t e f : ℚ) / arithmeticScale := by
  rcases e with ⟨p,j,a⟩
  rcases f with ⟨q,l,b⟩
  dsimp at hT
  let T := p+j+(q+l-t)
  let z : ℤ := 1-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2
  have hz : 0 ≤ 64+z := by dsimp [z,T]; omega
  have hexp : 65-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2 = 64+z := by dsimp [z]; ring
  have hp : (2 : ℚ)^((64+z).toNat) = (2 : ℚ)^64 * (2 : ℚ)^z := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hz, zpow_add₀ (by norm_num)]
    norm_num
  have hTD : T-D ≤ 24 := by dsimp [T]; omega
  have hf : ((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) = (Nat.factorial 24 : ℚ) := by
    have hn := Nat.factorial_mul_descFactorial (n := 24) (k := 24-(T-D)) (by omega)
    rw [Nat.sub_sub_self hTD] at hn
    exact_mod_cast hn
  dsimp [yEntry, yEntryIntegral]
  split_ifs with hd
  · change _ = _ / arithmeticScale
    rw [hexp]
    push_cast
    rw [hp]
    change _ = _ / ((2 : ℚ)^64 * (Nat.factorial 24 : ℚ))
    rw [← hf]
    have hn : ((T-D).factorial : ℚ) ≠ 0 := by positivity
    have hm : ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hf
      exact (ne_of_gt (show (0 : ℚ) < (Nat.factorial 24 : ℚ) by positivity)) hf.symm
    change _ = _ / ((2 : ℚ)^64 * (((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ)))
    field_simp
    ring
  · simp

private theorem sum_integral {Element : Type*} (xs : List Element) (f : Element → ℤ) (c : ℚ) :
    (xs.map (fun x => (f x : ℚ)/c)).sum = ((xs.map f).sum : ℚ)/c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

theorem yRow_eq_integral (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ))
    (ht : row.1 ≤ 16)
    (hT : ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24) :
    yRow D r s row = (yRowIntegral D r s row : ℚ) / arithmeticScale := by
  unfold yRow yRowIntegral
  calc
    _ = (row.2.2.map (fun e => (row.2.2.map (fun f =>
        (yEntryIntegral D r s row.1 e f : ℚ)/arithmeticScale)).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      congr 1
      apply List.map_congr_left
      intro f hf
      exact yEntry_eq_integral D r s row.1 e f ht (hT e he f hf)
    _ = _ := by simp_rw [sum_integral]

theorem rows_integral_bounds : ∀ row ∈ rows, row.1 ≤ 16 ∧
    ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24 := by
  decide +kernel

theorem source_yRow_eq_integral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegral D r s (rows[n]!) : ℚ) / arithmeticScale := by
  have hm : rows[n]! ∈ rows := by
    interval_cases n <;> decide +kernel
  exact yRow_eq_integral D r s _ (rows_integral_bounds _ hm).1 (rows_integral_bounds _ hm).2

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem yEntryIntegral_eq_fast (D r s t : ℕ) (e f : ℕ × ℕ × ℤ) :
    yEntryIntegral D r s t e f = yEntryIntegralFast D r s t e f := by
  simp only [yEntryIntegral, yEntryIntegralFast, V_eq_fast]

theorem yRowIntegral_eq_fast (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ)) :
    yRowIntegral D r s row = yRowIntegralFast D r s row := by
  simp only [yRowIntegral, yRowIntegralFast, yEntryIntegral_eq_fast]

theorem source_yRow_eq_fastIntegral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegralFast D r s (rows[n]!) : ℚ) / arithmeticScale := by
  rw [source_yRow_eq_integral D r s n hn, yRowIntegral_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_RowBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_yRow_eq_rowCompute (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (RowCompute.yRowIntegralFast D r s (RowCompute.rows[n]!) : ℚ) / arithmeticScale := by
  exact source_yRow_eq_fastIntegral D r s n hn

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_GramData16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem source_error_16_1_1 : Y 16 1 1 = (-2276708101299057121652517561/52428800000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 1 0 (by decide),
    source_yRow_eq_rowCompute 16 1 1 1 (by decide),
    source_yRow_eq_rowCompute 16 1 1 2 (by decide),
    source_yRow_eq_rowCompute 16 1 1 3 (by decide),
    source_yRow_eq_rowCompute 16 1 1 4 (by decide),
    source_yRow_eq_rowCompute 16 1 1 5 (by decide),
    source_yRow_eq_rowCompute 16 1 1 6 (by decide),
    computeRow_16_1_1_0, computeRow_16_1_1_1, computeRow_16_1_1_2, computeRow_16_1_1_3, computeRow_16_1_1_4, computeRow_16_1_1_5, computeRow_16_1_1_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_3 : Y 16 1 3 = (-39034614015379387104670971/13107200000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 3 0 (by decide),
    source_yRow_eq_rowCompute 16 1 3 1 (by decide),
    source_yRow_eq_rowCompute 16 1 3 2 (by decide),
    source_yRow_eq_rowCompute 16 1 3 3 (by decide),
    source_yRow_eq_rowCompute 16 1 3 4 (by decide),
    source_yRow_eq_rowCompute 16 1 3 5 (by decide),
    source_yRow_eq_rowCompute 16 1 3 6 (by decide),
    computeRow_16_1_3_0, computeRow_16_1_3_1, computeRow_16_1_3_2, computeRow_16_1_3_3, computeRow_16_1_3_4, computeRow_16_1_3_5, computeRow_16_1_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_5 : Y 16 1 5 = (78202406241711463127687271/83886080000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 5 0 (by decide),
    source_yRow_eq_rowCompute 16 1 5 1 (by decide),
    source_yRow_eq_rowCompute 16 1 5 2 (by decide),
    source_yRow_eq_rowCompute 16 1 5 3 (by decide),
    source_yRow_eq_rowCompute 16 1 5 4 (by decide),
    source_yRow_eq_rowCompute 16 1 5 5 (by decide),
    source_yRow_eq_rowCompute 16 1 5 6 (by decide),
    computeRow_16_1_5_0, computeRow_16_1_5_1, computeRow_16_1_5_2, computeRow_16_1_5_3, computeRow_16_1_5_4, computeRow_16_1_5_5, computeRow_16_1_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_7 : Y 16 1 7 = (23832834670493732956060989/209715200000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 7 0 (by decide),
    source_yRow_eq_rowCompute 16 1 7 1 (by decide),
    source_yRow_eq_rowCompute 16 1 7 2 (by decide),
    source_yRow_eq_rowCompute 16 1 7 3 (by decide),
    source_yRow_eq_rowCompute 16 1 7 4 (by decide),
    source_yRow_eq_rowCompute 16 1 7 5 (by decide),
    source_yRow_eq_rowCompute 16 1 7 6 (by decide),
    computeRow_16_1_7_0, computeRow_16_1_7_1, computeRow_16_1_7_2, computeRow_16_1_7_3, computeRow_16_1_7_4, computeRow_16_1_7_5, computeRow_16_1_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_9 : Y 16 1 9 = (22048584820368310367604441/52428800000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 9 0 (by decide),
    source_yRow_eq_rowCompute 16 1 9 1 (by decide),
    source_yRow_eq_rowCompute 16 1 9 2 (by decide),
    source_yRow_eq_rowCompute 16 1 9 3 (by decide),
    source_yRow_eq_rowCompute 16 1 9 4 (by decide),
    source_yRow_eq_rowCompute 16 1 9 5 (by decide),
    source_yRow_eq_rowCompute 16 1 9 6 (by decide),
    computeRow_16_1_9_0, computeRow_16_1_9_1, computeRow_16_1_9_2, computeRow_16_1_9_3, computeRow_16_1_9_4, computeRow_16_1_9_5, computeRow_16_1_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_11 : Y 16 1 11 = (2553473034802720354150827/26214400000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 11 0 (by decide),
    source_yRow_eq_rowCompute 16 1 11 1 (by decide),
    source_yRow_eq_rowCompute 16 1 11 2 (by decide),
    source_yRow_eq_rowCompute 16 1 11 3 (by decide),
    source_yRow_eq_rowCompute 16 1 11 4 (by decide),
    source_yRow_eq_rowCompute 16 1 11 5 (by decide),
    source_yRow_eq_rowCompute 16 1 11 6 (by decide),
    computeRow_16_1_11_0, computeRow_16_1_11_1, computeRow_16_1_11_2, computeRow_16_1_11_3, computeRow_16_1_11_4, computeRow_16_1_11_5, computeRow_16_1_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_1_15 : Y 16 1 15 = (-41435755574383986458435793/2621440000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 1 15 0 (by decide),
    source_yRow_eq_rowCompute 16 1 15 1 (by decide),
    source_yRow_eq_rowCompute 16 1 15 2 (by decide),
    source_yRow_eq_rowCompute 16 1 15 3 (by decide),
    source_yRow_eq_rowCompute 16 1 15 4 (by decide),
    source_yRow_eq_rowCompute 16 1 15 5 (by decide),
    source_yRow_eq_rowCompute 16 1 15 6 (by decide),
    computeRow_16_1_15_0, computeRow_16_1_15_1, computeRow_16_1_15_2, computeRow_16_1_15_3, computeRow_16_1_15_4, computeRow_16_1_15_5, computeRow_16_1_15_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_3_3 : Y 16 3 3 = (-374098046732570322778463991/1048576000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 3 3 0 (by decide),
    source_yRow_eq_rowCompute 16 3 3 1 (by decide),
    source_yRow_eq_rowCompute 16 3 3 2 (by decide),
    source_yRow_eq_rowCompute 16 3 3 3 (by decide),
    source_yRow_eq_rowCompute 16 3 3 4 (by decide),
    source_yRow_eq_rowCompute 16 3 3 5 (by decide),
    source_yRow_eq_rowCompute 16 3 3 6 (by decide),
    computeRow_16_3_3_0, computeRow_16_3_3_1, computeRow_16_3_3_2, computeRow_16_3_3_3, computeRow_16_3_3_4, computeRow_16_3_3_5, computeRow_16_3_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_3_5 : Y 16 3 5 = (2737552373685628655395239/41943040000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 3 5 0 (by decide),
    source_yRow_eq_rowCompute 16 3 5 1 (by decide),
    source_yRow_eq_rowCompute 16 3 5 2 (by decide),
    source_yRow_eq_rowCompute 16 3 5 3 (by decide),
    source_yRow_eq_rowCompute 16 3 5 4 (by decide),
    source_yRow_eq_rowCompute 16 3 5 5 (by decide),
    source_yRow_eq_rowCompute 16 3 5 6 (by decide),
    computeRow_16_3_5_0, computeRow_16_3_5_1, computeRow_16_3_5_2, computeRow_16_3_5_3, computeRow_16_3_5_4, computeRow_16_3_5_5, computeRow_16_3_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_3_7 : Y 16 3 7 = (22736583113602023500964129/524288000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 3 7 0 (by decide),
    source_yRow_eq_rowCompute 16 3 7 1 (by decide),
    source_yRow_eq_rowCompute 16 3 7 2 (by decide),
    source_yRow_eq_rowCompute 16 3 7 3 (by decide),
    source_yRow_eq_rowCompute 16 3 7 4 (by decide),
    source_yRow_eq_rowCompute 16 3 7 5 (by decide),
    source_yRow_eq_rowCompute 16 3 7 6 (by decide),
    computeRow_16_3_7_0, computeRow_16_3_7_1, computeRow_16_3_7_2, computeRow_16_3_7_3, computeRow_16_3_7_4, computeRow_16_3_7_5, computeRow_16_3_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_3_9 : Y 16 3 9 = (1851780972244557042321633/131072000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 3 9 0 (by decide),
    source_yRow_eq_rowCompute 16 3 9 1 (by decide),
    source_yRow_eq_rowCompute 16 3 9 2 (by decide),
    source_yRow_eq_rowCompute 16 3 9 3 (by decide),
    source_yRow_eq_rowCompute 16 3 9 4 (by decide),
    source_yRow_eq_rowCompute 16 3 9 5 (by decide),
    source_yRow_eq_rowCompute 16 3 9 6 (by decide),
    computeRow_16_3_9_0, computeRow_16_3_9_1, computeRow_16_3_9_2, computeRow_16_3_9_3, computeRow_16_3_9_4, computeRow_16_3_9_5, computeRow_16_3_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_3_11 : Y 16 3 11 = (507618379345280460543/1310720000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 3 11 0 (by decide),
    source_yRow_eq_rowCompute 16 3 11 1 (by decide),
    source_yRow_eq_rowCompute 16 3 11 2 (by decide),
    source_yRow_eq_rowCompute 16 3 11 3 (by decide),
    source_yRow_eq_rowCompute 16 3 11 4 (by decide),
    source_yRow_eq_rowCompute 16 3 11 5 (by decide),
    source_yRow_eq_rowCompute 16 3 11 6 (by decide),
    computeRow_16_3_11_0, computeRow_16_3_11_1, computeRow_16_3_11_2, computeRow_16_3_11_3, computeRow_16_3_11_4, computeRow_16_3_11_5, computeRow_16_3_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_5 : Y 16 5 5 = (-2533363535515609982834649/83886080000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 5 0 (by decide),
    source_yRow_eq_rowCompute 16 5 5 1 (by decide),
    source_yRow_eq_rowCompute 16 5 5 2 (by decide),
    source_yRow_eq_rowCompute 16 5 5 3 (by decide),
    source_yRow_eq_rowCompute 16 5 5 4 (by decide),
    source_yRow_eq_rowCompute 16 5 5 5 (by decide),
    source_yRow_eq_rowCompute 16 5 5 6 (by decide),
    computeRow_16_5_5_0, computeRow_16_5_5_1, computeRow_16_5_5_2, computeRow_16_5_5_3, computeRow_16_5_5_4, computeRow_16_5_5_5, computeRow_16_5_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_7 : Y 16 5 7 = (1549750421445905525422653/209715200000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 7 0 (by decide),
    source_yRow_eq_rowCompute 16 5 7 1 (by decide),
    source_yRow_eq_rowCompute 16 5 7 2 (by decide),
    source_yRow_eq_rowCompute 16 5 7 3 (by decide),
    source_yRow_eq_rowCompute 16 5 7 4 (by decide),
    source_yRow_eq_rowCompute 16 5 7 5 (by decide),
    source_yRow_eq_rowCompute 16 5 7 6 (by decide),
    computeRow_16_5_7_0, computeRow_16_5_7_1, computeRow_16_5_7_2, computeRow_16_5_7_3, computeRow_16_5_7_4, computeRow_16_5_7_5, computeRow_16_5_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_9 : Y 16 5 9 = (-611154627229412014141701/52428800000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 9 0 (by decide),
    source_yRow_eq_rowCompute 16 5 9 1 (by decide),
    source_yRow_eq_rowCompute 16 5 9 2 (by decide),
    source_yRow_eq_rowCompute 16 5 9 3 (by decide),
    source_yRow_eq_rowCompute 16 5 9 4 (by decide),
    source_yRow_eq_rowCompute 16 5 9 5 (by decide),
    source_yRow_eq_rowCompute 16 5 9 6 (by decide),
    computeRow_16_5_9_0, computeRow_16_5_9_1, computeRow_16_5_9_2, computeRow_16_5_9_3, computeRow_16_5_9_4, computeRow_16_5_9_5, computeRow_16_5_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_11 : Y 16 5 11 = (-578745616368603039939/41943040000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 11 0 (by decide),
    source_yRow_eq_rowCompute 16 5 11 1 (by decide),
    source_yRow_eq_rowCompute 16 5 11 2 (by decide),
    source_yRow_eq_rowCompute 16 5 11 3 (by decide),
    source_yRow_eq_rowCompute 16 5 11 4 (by decide),
    source_yRow_eq_rowCompute 16 5 11 5 (by decide),
    source_yRow_eq_rowCompute 16 5 11 6 (by decide),
    computeRow_16_5_11_0, computeRow_16_5_11_1, computeRow_16_5_11_2, computeRow_16_5_11_3, computeRow_16_5_11_4, computeRow_16_5_11_5, computeRow_16_5_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_13 : Y 16 5 13 = (-64505141078209101647091/1048576000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 13 0 (by decide),
    source_yRow_eq_rowCompute 16 5 13 1 (by decide),
    source_yRow_eq_rowCompute 16 5 13 2 (by decide),
    source_yRow_eq_rowCompute 16 5 13 3 (by decide),
    source_yRow_eq_rowCompute 16 5 13 4 (by decide),
    source_yRow_eq_rowCompute 16 5 13 5 (by decide),
    source_yRow_eq_rowCompute 16 5 13 6 (by decide),
    computeRow_16_5_13_0, computeRow_16_5_13_1, computeRow_16_5_13_2, computeRow_16_5_13_3, computeRow_16_5_13_4, computeRow_16_5_13_5, computeRow_16_5_13_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_5_15 : Y 16 5 15 = (-99002192076248555811717/524288000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 5 15 0 (by decide),
    source_yRow_eq_rowCompute 16 5 15 1 (by decide),
    source_yRow_eq_rowCompute 16 5 15 2 (by decide),
    source_yRow_eq_rowCompute 16 5 15 3 (by decide),
    source_yRow_eq_rowCompute 16 5 15 4 (by decide),
    source_yRow_eq_rowCompute 16 5 15 5 (by decide),
    source_yRow_eq_rowCompute 16 5 15 6 (by decide),
    computeRow_16_5_15_0, computeRow_16_5_15_1, computeRow_16_5_15_2, computeRow_16_5_15_3, computeRow_16_5_15_4, computeRow_16_5_15_5, computeRow_16_5_15_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_7_7 : Y 16 7 7 = (-11434119007650938281635057/524288000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 7 7 0 (by decide),
    source_yRow_eq_rowCompute 16 7 7 1 (by decide),
    source_yRow_eq_rowCompute 16 7 7 2 (by decide),
    source_yRow_eq_rowCompute 16 7 7 3 (by decide),
    source_yRow_eq_rowCompute 16 7 7 4 (by decide),
    source_yRow_eq_rowCompute 16 7 7 5 (by decide),
    source_yRow_eq_rowCompute 16 7 7 6 (by decide),
    computeRow_16_7_7_0, computeRow_16_7_7_1, computeRow_16_7_7_2, computeRow_16_7_7_3, computeRow_16_7_7_4, computeRow_16_7_7_5, computeRow_16_7_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_7_9 : Y 16 7 9 = (1484433801775108633948569/131072000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 7 9 0 (by decide),
    source_yRow_eq_rowCompute 16 7 9 1 (by decide),
    source_yRow_eq_rowCompute 16 7 9 2 (by decide),
    source_yRow_eq_rowCompute 16 7 9 3 (by decide),
    source_yRow_eq_rowCompute 16 7 9 4 (by decide),
    source_yRow_eq_rowCompute 16 7 9 5 (by decide),
    source_yRow_eq_rowCompute 16 7 9 6 (by decide),
    computeRow_16_7_9_0, computeRow_16_7_9_1, computeRow_16_7_9_2, computeRow_16_7_9_3, computeRow_16_7_9_4, computeRow_16_7_9_5, computeRow_16_7_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_7_11 : Y 16 7 11 = (207943103777772680639091/13107200000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 7 11 0 (by decide),
    source_yRow_eq_rowCompute 16 7 11 1 (by decide),
    source_yRow_eq_rowCompute 16 7 11 2 (by decide),
    source_yRow_eq_rowCompute 16 7 11 3 (by decide),
    source_yRow_eq_rowCompute 16 7 11 4 (by decide),
    source_yRow_eq_rowCompute 16 7 11 5 (by decide),
    source_yRow_eq_rowCompute 16 7 11 6 (by decide),
    computeRow_16_7_11_0, computeRow_16_7_11_1, computeRow_16_7_11_2, computeRow_16_7_11_3, computeRow_16_7_11_4, computeRow_16_7_11_5, computeRow_16_7_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_7_15 : Y 16 7 15 = (4777756237785689667105597/6553600000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 7 15 0 (by decide),
    source_yRow_eq_rowCompute 16 7 15 1 (by decide),
    source_yRow_eq_rowCompute 16 7 15 2 (by decide),
    source_yRow_eq_rowCompute 16 7 15 3 (by decide),
    source_yRow_eq_rowCompute 16 7 15 4 (by decide),
    source_yRow_eq_rowCompute 16 7 15 5 (by decide),
    source_yRow_eq_rowCompute 16 7 15 6 (by decide),
    computeRow_16_7_15_0, computeRow_16_7_15_1, computeRow_16_7_15_2, computeRow_16_7_15_3, computeRow_16_7_15_4, computeRow_16_7_15_5, computeRow_16_7_15_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_9_9 : Y 16 9 9 = (-621920505954394918130013/32768000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 9 9 0 (by decide),
    source_yRow_eq_rowCompute 16 9 9 1 (by decide),
    source_yRow_eq_rowCompute 16 9 9 2 (by decide),
    source_yRow_eq_rowCompute 16 9 9 3 (by decide),
    source_yRow_eq_rowCompute 16 9 9 4 (by decide),
    source_yRow_eq_rowCompute 16 9 9 5 (by decide),
    source_yRow_eq_rowCompute 16 9 9 6 (by decide),
    computeRow_16_9_9_0, computeRow_16_9_9_1, computeRow_16_9_9_2, computeRow_16_9_9_3, computeRow_16_9_9_4, computeRow_16_9_9_5, computeRow_16_9_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_9_11 : Y 16 9 11 = (-28769175431642817466911/3276800000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 9 11 0 (by decide),
    source_yRow_eq_rowCompute 16 9 11 1 (by decide),
    source_yRow_eq_rowCompute 16 9 11 2 (by decide),
    source_yRow_eq_rowCompute 16 9 11 3 (by decide),
    source_yRow_eq_rowCompute 16 9 11 4 (by decide),
    source_yRow_eq_rowCompute 16 9 11 5 (by decide),
    source_yRow_eq_rowCompute 16 9 11 6 (by decide),
    computeRow_16_9_11_0, computeRow_16_9_11_1, computeRow_16_9_11_2, computeRow_16_9_11_3, computeRow_16_9_11_4, computeRow_16_9_11_5, computeRow_16_9_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_9_13 : Y 16 9 13 = (1147904288009241919132977/16384000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 9 13 0 (by decide),
    source_yRow_eq_rowCompute 16 9 13 1 (by decide),
    source_yRow_eq_rowCompute 16 9 13 2 (by decide),
    source_yRow_eq_rowCompute 16 9 13 3 (by decide),
    source_yRow_eq_rowCompute 16 9 13 4 (by decide),
    source_yRow_eq_rowCompute 16 9 13 5 (by decide),
    source_yRow_eq_rowCompute 16 9 13 6 (by decide),
    computeRow_16_9_13_0, computeRow_16_9_13_1, computeRow_16_9_13_2, computeRow_16_9_13_3, computeRow_16_9_13_4, computeRow_16_9_13_5, computeRow_16_9_13_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_16_9_15 : Y 16 9 15 = (68877548037338038801803/1638400000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 16 9 15 0 (by decide),
    source_yRow_eq_rowCompute 16 9 15 1 (by decide),
    source_yRow_eq_rowCompute 16 9 15 2 (by decide),
    source_yRow_eq_rowCompute 16 9 15 3 (by decide),
    source_yRow_eq_rowCompute 16 9 15 4 (by decide),
    source_yRow_eq_rowCompute 16 9 15 5 (by decide),
    source_yRow_eq_rowCompute 16 9 15 6 (by decide),
    computeRow_16_9_15_0, computeRow_16_9_15_1, computeRow_16_9_15_2, computeRow_16_9_15_3, computeRow_16_9_15_4, computeRow_16_9_15_5, computeRow_16_9_15_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem error_16_oai : errorRational 16 = candidateY_16 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_error_16_1_1
  · exact source_error_16_1_3
  · exact source_error_16_1_5
  · exact source_error_16_1_7
  · exact source_error_16_1_9
  · exact source_error_16_1_11
  · exact source_error_16_1_13
  · exact source_error_16_1_15
  · exact source_error_16_3_1
  · exact source_error_16_3_3
  · exact source_error_16_3_5
  · exact source_error_16_3_7
  · exact source_error_16_3_9
  · exact source_error_16_3_11
  · exact source_error_16_3_13
  · exact source_error_16_3_15
  · exact source_error_16_5_1
  · exact source_error_16_5_3
  · exact source_error_16_5_5
  · exact source_error_16_5_7
  · exact source_error_16_5_9
  · exact source_error_16_5_11
  · exact source_error_16_5_13
  · exact source_error_16_5_15
  · exact source_error_16_7_1
  · exact source_error_16_7_3
  · exact source_error_16_7_5
  · exact source_error_16_7_7
  · exact source_error_16_7_9
  · exact source_error_16_7_11
  · exact source_error_16_7_13
  · exact source_error_16_7_15
  · exact source_error_16_9_1
  · exact source_error_16_9_3
  · exact source_error_16_9_5
  · exact source_error_16_9_7
  · exact source_error_16_9_9
  · exact source_error_16_9_11
  · exact source_error_16_9_13
  · exact source_error_16_9_15
  · exact source_error_16_11_1
  · exact source_error_16_11_3
  · exact source_error_16_11_5
  · exact source_error_16_11_7
  · exact source_error_16_11_9
  · exact source_error_16_11_11
  · exact source_error_16_11_13
  · exact source_error_16_11_15
  · exact source_error_16_13_1
  · exact source_error_16_13_3
  · exact source_error_16_13_5
  · exact source_error_16_13_7
  · exact source_error_16_13_9
  · exact source_error_16_13_11
  · exact source_error_16_13_13
  · exact source_error_16_13_15
  · exact source_error_16_15_1
  · exact source_error_16_15_3
  · exact source_error_16_15_5
  · exact source_error_16_15_7
  · exact source_error_16_15_9
  · exact source_error_16_15_11
  · exact source_error_16_15_13
  · exact source_error_16_15_15

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.error_16_oai := @OAI.Laughlin.Certificate.error_16_oai
