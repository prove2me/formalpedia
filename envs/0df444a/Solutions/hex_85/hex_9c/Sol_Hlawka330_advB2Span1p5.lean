-- Prove2me | solution 1 for Hlawka330.advB2Span1p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:58:55.675505+00:00
-- url     : https://prove2.me/submissions/96cba8d1-a076-4645-bc2d-a239c2e9cecb

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221391790365, 10221391790368), (10444192637219, 10444192637222), (10668389954826, 10668389954829),
  (10893971456634, 10893971456637), (11120925143861, 11120925143864), (11349239294661, 11349239294664), (11578902453862, 11578902453865),
  (11809903423211, 11809903423214), (12042231252116, 12042231252119), (12275875228842, 12275875228845), (12510824872130, 12510824872133),
  (12747069923228, 12747069923231), (12984600338287, 12984600338290), (13223406281126, 13223406281129), (13463478116317, 13463478116320),
  (13704806402594, 13704806402597), (13947381886559, 13947381886562), (14191195496659, 14191195496662), (14436238337434, 14436238337437),
  (14682501684016, 14682501684019), (14929976976858, 14929976976861), (15178655816686, 15178655816689), (15428529959670, 15428529959673),
  (15679591312785, 15679591312788), (15931831929367, 15931831929370), (16185244004847, 16185244004850), (16439819872657, 16439819872660),
  (16695552000296, 16695552000299), (16952432985550, 16952432985553), (17210455552858, 17210455552861), (17469612549820, 17469612549823),
  (17729896943830, 17729896943833), (17991301818846, 17991301818849), (18253820372269, 18253820372272), (18517445911944, 18517445911947),
  (18782171853262, 18782171853265), (19047991716378, 19047991716381), (19314899123517, 19314899123520), (19582887796380, 19582887796383),
  (19851951553640, 19851951553643), (20122084308524, 20122084308527), (20393280066477, 20393280066480), (20665532922910, 20665532922913),
  (20938837061015, 20938837061018), (21213186749661, 21213186749664), (21488576341355, 21488576341358), (21765000270271, 21765000270274),
  (22042453050343, 22042453050346), (22320929273417, 22320929273420), (22600423607465, 22600423607468), (22880930794854, 22880930794857),
  (23162445650666, 23162445650669), (23444963061079, 23444963061082), (23728477981785, 23728477981788), (24012985436467, 24012985436470),
  (24298480515317, 24298480515320), (24584958373599, 24584958373602), (24872414230256, 24872414230259), (25160843366554, 25160843366557),
  (25450241124771, 25450241124774), (25740602906924, 25740602906927), (26031924173525, 26031924173528), (26324200442382, 26324200442385),
  (26617427287425, 26617427287428)
]

def supportGridAdverse375BLower330B2Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B2Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span1N64 : supportGridAdverse375BLower330B2Span1N64.Valid (137/97:ℚ) (137/97:ℚ) := by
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
private def cap_adv330B2Span1p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_0_valid : cap_adv330B2Span1p5_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_1_valid : cap_adv330B2Span1p5_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_2_valid : cap_adv330B2Span1p5_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_3_valid : cap_adv330B2Span1p5_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_4_valid : cap_adv330B2Span1p5_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_5_valid : cap_adv330B2Span1p5_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_6_valid : cap_adv330B2Span1p5_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_7_valid : cap_adv330B2Span1p5_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span1p5_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span1p5_0_8_valid : cap_adv330B2Span1p5_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span1p5_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span1p5_0 : ChartReplay 64 111 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span1N64 (by decide) (137/97:ℚ) 210637114720890714032937951992589520747415676443583761772257829836391153017229987179049360058102260552496718552675610827180043537735986593109718730243652834760944370289465484425480417822090736147053798747467943033977052572267957534225912490893530153618359490458256278679911124616626614601504021931383221516302260876590044835011974741314801544733959716733378307942385329552281471930910933299616979326836853637397936995358187777864322881876257003358922283253021784746461709573543242071444601393762346750433626128148219467901685736653192318614584317954120532967819160375511394049530343191697943451549963239664722274766918471221819568735512619733671821312025009639456921695672775030850099000403597060542426893017550631564144896619613797925165053104596793231020639878704028018089222267769983036588650745216785065432924534230117393403056295802141690883385697806004165924106272231642729577327006357276641699010815900206969955287904971307392514097321106072278285841512433293837254358746337924055355129404434756317196344045578003734667275632681623678174398576095234117907127039257114737192726075271356623277625448877730644413979207180720518427779996191980593754617796474479574910727395909099428909195900016026240422743542756774293536799758815074915785033045209367376276654524245545840724897372200273867404753353812215109271219010564505690588907170895181459719901260513810518666802636874656349743129813918785004929588006871233465832112964979219617277444906896398873649481807212373481641564354763112030375718391307694712882454084908795052942153530825436781911222594330353616996474912274124027744241057957997940459164518016052307534258550179158663783091906037237994924507654758172849338209603669239891833551354286652747488799345575295668682613152415990511025627384074977701725148675179308285584240580062113996197488846487548369986146881151032307620528217492412014540037165421503382687692729336857192721252388043433473032168870998358451637200815649196243387443521687056003758186296990458880054516547133368712239896580145474476849852410087299555562132669937724042616275950919979089506847476038243951611841135139083760111286951912218550701293944098457927986995274247948986297967554984516409588646749822509187889282314346056208685373422923736296091361514102616229446305274309177553412408714852612790523977239888277903325381121485024614690490847492190045694943956513645342179301963518677114446584360834283096869703829768647124870554081501416016450709007142943219021854416598737673739209889291049976882065130553639019740916951345627199481607909916440850229614683930810363187843394327946941298141779472425544591675167570314888804583790043988884088385736544691541100882798078742674090402312791626300022375068276981063138055508029166883306563975365298899491930561105797115042901577319425985070518202226410617447648770960244227672495859651692824077292515288421921729536056599060894308622815041845 j.val
  caps := ![cap_adv330B2Span1p5_0_0,cap_adv330B2Span1p5_0_1,cap_adv330B2Span1p5_0_2,cap_adv330B2Span1p5_0_3,cap_adv330B2Span1p5_0_4,cap_adv330B2Span1p5_0_5,cap_adv330B2Span1p5_0_6,cap_adv330B2Span1p5_0_7,cap_adv330B2Span1p5_0_8]
  extra := asRow 0 0

private def leaf_adv330B2Span1p5_0_0 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3830716207751082621843717320907678742196988207624641860088158729076326876441391954443661909766010224005619319345203361369092414240065800100468035317318079445144504118450998802622937809582709097204641288523056409697036380257841126785864823989526658 (-27575582169939957/6250000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_1 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3792883352487079237760484686258616697999127759903839760834584427257957886223501646175430232397733536721178722574948322844660071007297698385824251867951203207540666974409526126543939242452859655787684695770169345814322122343547845949866359825535106 (-218425930764309381/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_2 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3732015841364693093673600904890622378423780160548423118494685771850741962908142600928539224574311495701287076650359224677502611672436874222882852579562612341833140916063981768627297971040905817008217934624657085607461909445770272256995848020377730 (-214920670115434917/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_3 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3819334532240509601419336468530471157005133758727783362963672829227673970005299902941713811950552223115740150781487696640559669848172826662621407613711958855278712423962974034210051569794545946428514240604992937956293087129147628519486514397061248 (-6873412753617957/1562500000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_4 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3823079247470924651745093629945633924413297142525452663614521921643085431246167124017571128623188009294680205639535241095133925262995606378470988754065199374406702439608956541696129588490651282692605102306094859390696666515868925351133142202646658 (-110082428700371229/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_5 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3816028291052919447855910864945699368719100429219871987379913851064974401265775303894717382822208482737972726615786563375741734529415347432860147741456262730069933535594220275132563334779290262648140139596809090838826319475368140887387110825881730 (-109879402977791943/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_6 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3734679452661314325928834533530275499310853573900667710027603157390120470844095069686184072369931813606038998781300469430174532925551896817008539212177703581699619309113333510231823871724525409011257314426077029711195882783819974822910263144296578 (-107537029620919803/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_7 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3811534934920825387317069034476492438847137107407883804147578268586093301423370312284494790180111261192672752356851780148727813318754697045498882520227295186733473675712742578892075942583226725157338447423082930243836893080509673439888226809700482 (-219500042073560859/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_8 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3721115721521444383737772219606563398190026769958236227789301428194509077234281499683771918432747314935512762686894525573166893672307120215662254306124241567050037790085216133437130870929779258732283472002230045877212031092691622967290609861509250 (-107146472568802251/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_9 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3791210253896916918279481000080968800732371084553940831754780263722144711156763861308500958289751894848598282721254579270183215294156327082816245774496394939783117684091618646779129120747878080385464397451347010121659893566910935074549971014639746 (-218329579935586431/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_10 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3512583051216148782438769233515624721344259177222619464437488779237309864669764266192517661907521394219870194265528142735858805778463740756419467274320277608540841324459821682717779748101674264672769116759728913423786982831568111205882833180061826 (-53821596671479377/12500000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_11 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3752091513724623055222137242637642756831299208194411458531977699772308035335032461698983873892609203468726276951237750484032038483618059785662746453974731507224551873527091289447200502971600792856225845105003114467250320426884873388347559034294402 (-10803839568069837/2500000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_12 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3828964160911912386418486921820915509942142693952588850800747813260264600753013565337329834380489420048656552783679138172682807067752008414806539099634357969376262350745992782797204076617469558310556241392900003388667349191032727770998626679632002 (-220503760892670381/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_13 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3680119127831422753844117202984218061698196785692908894517147354958665590195995640874586707379145407597461076349257333830378542510404273963162452072677629553566641076540059379604284927318634591671736960037692141257011478226871046079820252050419842 (-220435636368133563/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_14 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3122546975954001235721293924954110837475724190670012458588715948029765455998266269434505891797984337661599884287998424561342486137597842322368843185486186025847481487159175406346371277222676320262330635033872669616845847535402097952621310560940162 (-216707693220459687/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_15 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3256371837679663624488164703104845879261430001391476537831104046241678565642234969086535423515385449901114549522625438839964828644767462023343474413566497964003349043232770633637429917155099545958105993053576488061747066342611172577046305275805826 (-215553218994326001/50000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_16 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3817863662025569479490750062052448126542761934513173755697587661568575742946404151836461948002218075294972638469756291804976896572638239176837140159768342936031590276294227631585206243889166956531276914063359920118633954651590764032849905068777602 (-43972900122251721/10000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_17 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3790190334204931340048398094903468892590824824458814095810943292491461273851594578626483872138938326712205640874607983829487121882194559483903741508434430638572460479007963012693383867414445366951878523744162254004242407662349279152218350058868866 (-109135421398426293/25000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_18 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3775842251820462519784806544912708436440426553955182217491575416339468210298690203726732918436111595238368100392758492164968878113459389680389207211655684905489169379549707911208588965157008701188697521410284082201350879156320373757995418373132418 (-217444561398225991809/50000000000000000000:ℚ) true)
private def leaf_adv330B2Span1p5_0_19 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3661116771372803818746438720280409587696113340056869115898552263214534365512293488281946585684274929963236446590894588962170797091742106275577587881809793255253321994424069922816587259361966717941238694397777364173484504707793773900789811376554114 (-210837706928206539/50000000000000000:ℚ) true)

private def tree_adv330B2Span1p5_0 : ChartTree 111 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv330B2Span1p5_0_0)
                          (.leaf leaf_adv330B2Span1p5_0_1))
                        (.leaf leaf_adv330B2Span1p5_0_2))
                      (.leaf leaf_adv330B2Span1p5_0_3))
                    (.split 0 false
                      (.leaf leaf_adv330B2Span1p5_0_4)
                      (.leaf leaf_adv330B2Span1p5_0_5)))
                  (.leaf leaf_adv330B2Span1p5_0_6))
                (.leaf leaf_adv330B2Span1p5_0_7))
              (.leaf leaf_adv330B2Span1p5_0_8))
            (.split 2 false
              (.leaf leaf_adv330B2Span1p5_0_9)
              (.leaf leaf_adv330B2Span1p5_0_10)))
          (.leaf leaf_adv330B2Span1p5_0_11))
        (.split 1 false
          (.leaf leaf_adv330B2Span1p5_0_12)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B2Span1p5_0_13)
              (.leaf leaf_adv330B2Span1p5_0_14))
            (.leaf leaf_adv330B2Span1p5_0_15))))
      (.leaf leaf_adv330B2Span1p5_0_16))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B2Span1p5_0_17)
        (.leaf leaf_adv330B2Span1p5_0_18))
      (.leaf leaf_adv330B2Span1p5_0_19))

private theorem support_adv330B2Span1p5_0 : ∀ j, ((model_adv330B2Span1p5_0.support j).witness).Valid supportGridAdverse375BLower330B2Span1N64 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span1p5_0_0_valid : leaf_adv330B2Span1p5_0_0.Valid model_adv330B2Span1p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B2Span1p5_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_1_valid : leaf_adv330B2Span1p5_0_1.Valid model_adv330B2Span1p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span1p5_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_2_valid : leaf_adv330B2Span1p5_0_2.Valid model_adv330B2Span1p5_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B2Span1p5_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_3_valid : leaf_adv330B2Span1p5_0_3.Valid model_adv330B2Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B2Span1p5_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_4_valid : leaf_adv330B2Span1p5_0_4.Valid model_adv330B2Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B2Span1p5_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_5_valid : leaf_adv330B2Span1p5_0_5.Valid model_adv330B2Span1p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B2Span1p5_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_6_valid : leaf_adv330B2Span1p5_0_6.Valid model_adv330B2Span1p5_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B2Span1p5_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_7_valid : leaf_adv330B2Span1p5_0_7.Valid model_adv330B2Span1p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B2Span1p5_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_8_valid : leaf_adv330B2Span1p5_0_8.Valid model_adv330B2Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B2Span1p5_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_9_valid : leaf_adv330B2Span1p5_0_9.Valid model_adv330B2Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B2Span1p5_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_10_valid : leaf_adv330B2Span1p5_0_10.Valid model_adv330B2Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B2Span1p5_0_10 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_11_valid : leaf_adv330B2Span1p5_0_11.Valid model_adv330B2Span1p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B2Span1p5_0_11 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_12_valid : leaf_adv330B2Span1p5_0_12.Valid model_adv330B2Span1p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B2Span1p5_0_12 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_13_valid : leaf_adv330B2Span1p5_0_13.Valid model_adv330B2Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B2Span1p5_0_13 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_14_valid : leaf_adv330B2Span1p5_0_14.Valid model_adv330B2Span1p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span1p5_0_14 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_15_valid : leaf_adv330B2Span1p5_0_15.Valid model_adv330B2Span1p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B2Span1p5_0_15 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_16_valid : leaf_adv330B2Span1p5_0_16.Valid model_adv330B2Span1p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B2Span1p5_0_16 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_17_valid : leaf_adv330B2Span1p5_0_17.Valid model_adv330B2Span1p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B2Span1p5_0_17 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_18_valid : leaf_adv330B2Span1p5_0_18.Valid model_adv330B2Span1p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B2Span1p5_0_18 (by decide +kernel)
private theorem leaf_adv330B2Span1p5_0_19_valid : leaf_adv330B2Span1p5_0_19.Valid model_adv330B2Span1p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span1p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B2Span1p5_0_19 (by decide +kernel)

private theorem valid_adv330B2Span1p5_0 : tree_adv330B2Span1p5_0.Valid model_adv330B2Span1p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span1p5_0_0_valid,leaf_adv330B2Span1p5_0_1_valid⟩,leaf_adv330B2Span1p5_0_2_valid⟩,leaf_adv330B2Span1p5_0_3_valid⟩,⟨leaf_adv330B2Span1p5_0_4_valid,leaf_adv330B2Span1p5_0_5_valid⟩⟩,leaf_adv330B2Span1p5_0_6_valid⟩,leaf_adv330B2Span1p5_0_7_valid⟩,leaf_adv330B2Span1p5_0_8_valid⟩,⟨leaf_adv330B2Span1p5_0_9_valid,leaf_adv330B2Span1p5_0_10_valid⟩⟩,leaf_adv330B2Span1p5_0_11_valid⟩,⟨leaf_adv330B2Span1p5_0_12_valid,⟨⟨leaf_adv330B2Span1p5_0_13_valid,leaf_adv330B2Span1p5_0_14_valid⟩,leaf_adv330B2Span1p5_0_15_valid⟩⟩⟩,leaf_adv330B2Span1p5_0_16_valid⟩,⟨⟨leaf_adv330B2Span1p5_0_17_valid,leaf_adv330B2Span1p5_0_18_valid⟩,leaf_adv330B2Span1p5_0_19_valid⟩⟩

theorem middlePrimal_replay_adv330B2Span1p5_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span1p5_0.orders model_adv330B2Span1p5_0.signs := by
    simpa only [model_adv330B2Span1p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span1p5_0.orders model_adv330B2Span1p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span1p5_0.orders model_adv330B2Span1p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span1p5_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span1p5_0_0_valid
    · exact cap_adv330B2Span1p5_0_1_valid
    · exact cap_adv330B2Span1p5_0_2_valid
    · exact cap_adv330B2Span1p5_0_3_valid
    · exact cap_adv330B2Span1p5_0_4_valid
    · exact cap_adv330B2Span1p5_0_5_valid
    · exact cap_adv330B2Span1p5_0_6_valid
    · exact cap_adv330B2Span1p5_0_7_valid
    · exact cap_adv330B2Span1p5_0_8_valid
  have hExtra : model_adv330B2Span1p5_0.extra.eval (chartPoint p X)≤model_adv330B2Span1p5_0.extra.bound := by
    simp only [model_adv330B2Span1p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span1p5_0.signs i (model_adv330B2Span1p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span1p5_0 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridAdverse375BLower330B2Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span1N64,support_adv330B2Span1p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span1p5_0 valid_adv330B2Span1p5_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(137/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span1p5_0 p ha hb X h

#print axioms solution
