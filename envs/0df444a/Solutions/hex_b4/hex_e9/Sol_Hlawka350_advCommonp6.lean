-- Prove2me | solution 1 for Hlawka350.advCommonp6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:27:05.384128+00:00
-- url     : https://prove2.me/submissions/d8eb43a0-7d2d-44b1-860f-125cf2d73d0b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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
private def cap_adv350Common_23_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_0_valid : cap_adv350Common_23_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_1_valid : cap_adv350Common_23_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_2_valid : cap_adv350Common_23_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_3_valid : cap_adv350Common_23_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_4_valid : cap_adv350Common_23_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_5_valid : cap_adv350Common_23_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_6_valid : cap_adv350Common_23_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_6) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_7_valid : cap_adv350Common_23_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_23_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_23_8_valid : cap_adv350Common_23_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_23_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_23 : ChartReplay 64 79 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 67264553823004127470664861026195332325276886918313583139497050581806269496650553739760662407839153274389070998430229300343264375688747187805183197054494152995983491013220051886340501059312947314602599235122525580371580390632686292958250383947836494056671355693267204774119396715021365275795806782436581485770435416388671970633554796449803478685656036496510163417913318893697493529627146815976505462841525552922620418936233536471163621110872335112501823621639733083853677663547353224196365334154782860062745420699532545716858274727396825608128703118515971973739318268251166630950091364003298774678571912670068573078313260881593484556910899229271963204885601473643523075233561641932245523293911146856391183845711608629635423930176567846267239649290107174703365026684636903430124627572867291642062611362836421871563312037774148131127640336156221205629404936396258678977739198783111372590872821665845929138417645434486340626450415506490328340903245955913594872409774592147514160997199691738866978938461019837177757468481545336391701333927649310121679861625854007901391381441557780450307141041143140920042555808911452177456351781491685673086536729079491619842411307432277699180732329743850380319775277012900494147813658857330063841696187688621492767032842199594784019368372687928646101737317267884351543994774129743912363759677954050797695354887595121000676857466343801296583617957433870987690307549620192518455898761687961571084357930864315944614309367520953365103305521307225608657084137854923552191190014810978721144910903708527386585761411657638602698849276977687866567817324691107024017923329189488275187398044241678357534861927247499222270100741812485175397071950949806576763194846455144725529824724011821547998868270456145405209091143864221571781980620340262613883686442383727999875577371824652377678275366324506536686048028164688600344512794919334025067064389903272001957943084430609951065301348931430570110279775973427551705368879912099048114106975850591572176912043078044182158305446747351258929502679497952961244642575802671895016301016131 j.val
  caps := ![cap_adv350Common_23_0,cap_adv350Common_23_1,cap_adv350Common_23_2,cap_adv350Common_23_3,cap_adv350Common_23_4,cap_adv350Common_23_5,cap_adv350Common_23_6,cap_adv350Common_23_7,cap_adv350Common_23_8]
  extra := asRow 0 0

private def leaf_adv350Common_23_0 : ReplayLeaf 79 9 := (decodeReplayLeaf 14 10682420407699620338285306029215553225221167522166416433250462495787123592817402761125962647093955338231914349265340984781095333554377727962384729117857402279242629691708166187076406754112060838466686965348425629952 (-1124399255214691180401/250000000000000000000:ℚ) true)
private def leaf_adv350Common_23_1 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 225087579669383265505978812376547144801055251361989410703744790497288855342973403639986801559163002959374928259704734771208733770009998776860622807380135231244407048109534866151211374604302600726771624877112025865552503872562896955321390487257344 (-223222944886490965503/50000000000000000000:ℚ) true)
private def leaf_adv350Common_23_2 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 868204313832573162140528343384426775289421027012323531044524346760889131182241151811742990918610873474796188787625757235905235462020089253503438077640392756510192268191603756470331749665732351655440998031966351898645367168202216235811432983388419 (-574467118791294610497/125000000000000000000:ℚ) true)
private def leaf_adv350Common_23_3 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 490225206823914995734694467698242343041556571816414772294272002336587382509348946115614893929469345303725132615851655729464906235535451187853819615533137127128542440035267469021223463661960058543146490725566268498376021148465420764307569329144067 (-2222276431873397190507/500000000000000000000:ℚ) true)
private def leaf_adv350Common_23_4 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 859675194058841219470872868890320123021704408705907214210512194092607149141068063536471300041472754463961143896584067924724082601381725752206687227236834795679800000608171500952925993374259968692454622521497681096753361419736051056573221302563072 (-230004069313951181757/50000000000000000000:ℚ) true)
private def leaf_adv350Common_23_5 : ReplayLeaf 79 9 := (decodeReplayLeaf 11 1115327971862687591628801915185889953951650743444626936260460283483023336633251185551676591504420286438264278179208825375865691043287658609264590857512867069259666260227 (-449488483357617847599/100000000000000000000:ℚ) true)
private def leaf_adv350Common_23_6 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3204629191745496534120832528464567076055871950602680332754775207913697697578841767166091538606755258182580527380918118647042929038645566589791612596648452708595390262195201686637311309178897139139317327395390290875576893678601220216270938076233984 (-289887954807657713109/62500000000000000000:ℚ) true)
private def leaf_adv350Common_23_7 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1391918762878311847472973419063001112413139338374455783067689573584101604247894488171878837127894757636119778999086313441980886729741006731708503523699873866467121692457678958916835428259374744571740873768527471124192871129434498537487419652456704 (-287008818180417100167/62500000000000000000:ℚ) true)
private def leaf_adv350Common_23_8 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1669435402545897235282653077742945431310877431919087622144768846756395312554374678355242823638477688160672169331701427094426230017392014537538480578076650338590150744771250994247540334923323340478246134222308894523859162619972495507204896802095360 (-57328565652777733623/12500000000000000000:ℚ) true)
private def leaf_adv350Common_23_9 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2485269130304052341059375881135300325296952042803009439205997325811717875493069015432597494167001697781043260215839516888891945725498541701667080460707457240858054955411606405478968275943633849708110383420219211333588556618328973252567013971833088 (-2296553363141637568497/500000000000000000000:ℚ) true)
private def leaf_adv350Common_23_10 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1256560570396263162115670367002679725932015954105028764809924559240847579667590579028710394730791646761288227034409151170367260210157827919914457093776215824062444752650988056885421593859235537947333582118461806202346259995265222759318457262694656 (-2314718134752408063591/500000000000000000000:ℚ) true)
private def leaf_adv350Common_23_11 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1040601320875553987769563281145649494399603772108398626344792689507871843398389586898829650243776505398888830804851422676745298428451029434035087384025653542257981097912414990902571717614608513857224886718649129301321665500504369653062170477428995 (-1156258643502499891629/250000000000000000000:ℚ) true)
private def leaf_adv350Common_23_12 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 828071201964677326858818624637317338000391431691253491990717563147805043947157770036520235050534996269278580777912597718533307031926562476277322926735797492132680283966863764166329526955398561418693138610889491435227533545352003414612972112388225 (-1156216285425162877587/250000000000000000000:ℚ) true)
private def leaf_adv350Common_23_13 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3321372423779318067316232292993138759298689372987060196562878029760173750424906536593907687553622544135192179360484066995358293724641787571755653544386496232688059425979806072700173712953370737187482594661890974797172437912379861749612274074616068 (-289909018626011378247/62500000000000000000:ℚ) true)
private def leaf_adv350Common_23_14 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1237152376699836762201616847806290560966164345122494694897618542068083204231740512221267826103596665140370474828437387688748670929604662707541539003356241624583205507985456711309731346420045612494202799347514727472137908708604461098070520017613061 (-45923423987980947/10000000000000000:ℚ) true)
private def leaf_adv350Common_23_15 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1613036112266824598236906837186592390435934245243679608062603630336099919241095905938458327285868206585165245588380570140503214155082339492596706098875629991434734522153547286440244147804666609774796452024745801746749536020166483368008745938530566 (-1146596994708343497729/250000000000000000000:ℚ) true)
private def leaf_adv350Common_23_16 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2366275495492996937854716913747837842130822529583040017714723406354206561182409878135499675805405888335403675776481332274323332046116430026094948216744542343414507497856763608651789740767342938463834613923087155527446859901211199741805254949835012 (-2295916224118003674747/500000000000000000000:ℚ) true)
private def leaf_adv350Common_23_17 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1268645408866328294310474253737580123750016732302429985546099049825492671974507979001842258494504351501396251825566678981907420155727886628191713302414838191416213567886547037075121070336966150758900107441694454292827615812937094330496286553821444 (-289543052604759329649/62500000000000000000:ℚ) true)
private def leaf_adv350Common_23_18 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1449508423968310137955799047808417352941734626883540067456249754494744987864503893298573352492186912159504168068449424426217252435071571509998718603300313562549544631677528627358162164557721001415957944802225533626448031291336884405072774005068036 (-463790735231667576747/100000000000000000000:ℚ) true)
private def leaf_adv350Common_23_19 : ReplayLeaf 79 9 := (decodeReplayLeaf 15 781678077635173520300803808424788621172764618185452278934639888476485341142059853697504882810210243330013667178202568990242666816801505759726983681963484349976069513212542704667389942404251603895024965691015536199328688429145931906 (-46218088316248534611/10000000000000000000:ℚ) true)
private def leaf_adv350Common_23_20 : ReplayLeaf 79 9 := (decodeReplayLeaf 15 1109036766498053583368793562312512038133993152284002007524881319611638872701128201611257107100531281043368990269860371486622986828707089508546971207056922021514302672928378111904074307981315596938795529741613889789637074115911672068 (-2266945276061700572739/500000000000000000000:ℚ) true)
private def leaf_adv350Common_23_21 : ReplayLeaf 79 9 := (decodeReplayLeaf 12 8206568935871206954697459846907708309711022503785074094470205054746056627495047184805865929765045637192711717346823493783739119097278810341810641792473457835677075445757208908283347204 (-2269702338943369983333/500000000000000000000:ℚ) true)

private def tree_adv350Common_23 : ChartTree 79 9 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_23_0)
          (.leaf leaf_adv350Common_23_1))
        (.split 1 true
          (.leaf leaf_adv350Common_23_2)
          (.leaf leaf_adv350Common_23_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_23_4)
          (.leaf leaf_adv350Common_23_5))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_23_6)
              (.split 1 false
                (.leaf leaf_adv350Common_23_7)
                (.leaf leaf_adv350Common_23_8)))
            (.split 2 false
              (.leaf leaf_adv350Common_23_9)
              (.leaf leaf_adv350Common_23_10)))
          (.leaf leaf_adv350Common_23_11))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv350Common_23_12)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_23_13)
              (.split 0 false
                (.leaf leaf_adv350Common_23_14)
                (.leaf leaf_adv350Common_23_15)))
            (.split 2 false
              (.leaf leaf_adv350Common_23_16)
              (.leaf leaf_adv350Common_23_17)))
          (.leaf leaf_adv350Common_23_18)))
      (.split 0 false
        (.leaf leaf_adv350Common_23_19)
        (.split 1 false
          (.leaf leaf_adv350Common_23_20)
          (.leaf leaf_adv350Common_23_21))))

private theorem support_adv350Common_23 : ∀ j, ((model_adv350Common_23.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_23_0_valid : leaf_adv350Common_23_0.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_23_0 (by decide +kernel)
private theorem leaf_adv350Common_23_1_valid : leaf_adv350Common_23_1.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_23_1 (by decide +kernel)
private theorem leaf_adv350Common_23_2_valid : leaf_adv350Common_23_2.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_23_2 (by decide +kernel)
private theorem leaf_adv350Common_23_3_valid : leaf_adv350Common_23_3.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_23_3 (by decide +kernel)
private theorem leaf_adv350Common_23_4_valid : leaf_adv350Common_23_4.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_23_4 (by decide +kernel)
private theorem leaf_adv350Common_23_5_valid : leaf_adv350Common_23_5.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_23_5 (by decide +kernel)
private theorem leaf_adv350Common_23_6_valid : leaf_adv350Common_23_6.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_23_6 (by decide +kernel)
private theorem leaf_adv350Common_23_7_valid : leaf_adv350Common_23_7.Valid model_adv350Common_23 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_23_7 (by decide +kernel)
private theorem leaf_adv350Common_23_8_valid : leaf_adv350Common_23_8.Valid model_adv350Common_23 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_23_8 (by decide +kernel)
private theorem leaf_adv350Common_23_9_valid : leaf_adv350Common_23_9.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_adv350Common_23_9 (by decide +kernel)
private theorem leaf_adv350Common_23_10_valid : leaf_adv350Common_23_10.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_adv350Common_23_10 (by decide +kernel)
private theorem leaf_adv350Common_23_11_valid : leaf_adv350Common_23_11.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv350Common_23_11 (by decide +kernel)
private theorem leaf_adv350Common_23_12_valid : leaf_adv350Common_23_12.Valid model_adv350Common_23 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_23_12 (by decide +kernel)
private theorem leaf_adv350Common_23_13_valid : leaf_adv350Common_23_13.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_23_13 (by decide +kernel)
private theorem leaf_adv350Common_23_14_valid : leaf_adv350Common_23_14.Valid model_adv350Common_23 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_23_14 (by decide +kernel)
private theorem leaf_adv350Common_23_15_valid : leaf_adv350Common_23_15.Valid model_adv350Common_23 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_23_15 (by decide +kernel)
private theorem leaf_adv350Common_23_16_valid : leaf_adv350Common_23_16.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv350Common_23_16 (by decide +kernel)
private theorem leaf_adv350Common_23_17_valid : leaf_adv350Common_23_17.Valid model_adv350Common_23 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_adv350Common_23_17 (by decide +kernel)
private theorem leaf_adv350Common_23_18_valid : leaf_adv350Common_23_18.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_23_18 (by decide +kernel)
private theorem leaf_adv350Common_23_19_valid : leaf_adv350Common_23_19.Valid model_adv350Common_23 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_23_19 (by decide +kernel)
private theorem leaf_adv350Common_23_20_valid : leaf_adv350Common_23_20.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_23_20 (by decide +kernel)
private theorem leaf_adv350Common_23_21_valid : leaf_adv350Common_23_21.Valid model_adv350Common_23 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_23_21 (by decide +kernel)

private theorem valid_adv350Common_23 : tree_adv350Common_23.Valid model_adv350Common_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_23_0_valid,leaf_adv350Common_23_1_valid⟩,⟨leaf_adv350Common_23_2_valid,leaf_adv350Common_23_3_valid⟩⟩,⟨⟨leaf_adv350Common_23_4_valid,leaf_adv350Common_23_5_valid⟩,⟨⟨⟨leaf_adv350Common_23_6_valid,⟨leaf_adv350Common_23_7_valid,leaf_adv350Common_23_8_valid⟩⟩,⟨leaf_adv350Common_23_9_valid,leaf_adv350Common_23_10_valid⟩⟩,leaf_adv350Common_23_11_valid⟩⟩⟩,⟨⟨leaf_adv350Common_23_12_valid,⟨⟨⟨leaf_adv350Common_23_13_valid,⟨leaf_adv350Common_23_14_valid,leaf_adv350Common_23_15_valid⟩⟩,⟨leaf_adv350Common_23_16_valid,leaf_adv350Common_23_17_valid⟩⟩,leaf_adv350Common_23_18_valid⟩⟩,⟨leaf_adv350Common_23_19_valid,⟨leaf_adv350Common_23_20_valid,leaf_adv350Common_23_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_23 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_23.orders model_adv350Common_23.signs := by
    simpa only [model_adv350Common_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_23.orders model_adv350Common_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_23.orders model_adv350Common_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_23.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_23_0_valid
    · exact cap_adv350Common_23_1_valid
    · exact cap_adv350Common_23_2_valid
    · exact cap_adv350Common_23_3_valid
    · exact cap_adv350Common_23_4_valid
    · exact cap_adv350Common_23_5_valid
    · exact cap_adv350Common_23_6_valid
    · exact cap_adv350Common_23_7_valid
    · exact cap_adv350Common_23_8_valid
  have hExtra : model_adv350Common_23.extra.eval (chartPoint p X)≤model_adv350Common_23.extra.bound := by
    simp only [model_adv350Common_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_23.signs i (model_adv350Common_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_23 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_23 valid_adv350Common_23
private def cap_adv350Common_24_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_24_0_valid : cap_adv350Common_24_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_24_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_24_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_24_7_valid : cap_adv350Common_24_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_24_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_24 : ChartReplay 64 24 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 628812067164905013102823492702882195267813725228842117787105856547949117929311685191072344156024550512596827608082992830401508729591993939507209046440798495659437114197897672411883818725778617646599082308500863974394423210843929453890932257524036294329354728608171598077908176810597028246076684912509625490208863104151854233467345724310800291026440536827092874104830700484624379443886747477901239032486275381040891025425335933846823563938859631514231605588887923545724397111020374178166145101189034943976277357973267254981556968593080145046983075279438254391393076866068696243726063090097301918283038063881892670142321306 j.val
  caps := ![cap_adv350Common_24_0,cap_adv350Common_23_0,cap_adv350Common_23_1,cap_adv350Common_23_3,cap_adv350Common_23_7,cap_adv350Common_23_4,cap_adv350Common_23_2,cap_adv350Common_24_7,cap_adv350Common_23_8]
  extra := asRow 0 0

private def leaf_adv350Common_24_0 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 455953800581148401091409156006898536698320085657266712831512096496090957074683497887525620223741164388113351850303941410943652059166548163261510905895073327772036854981629138956946813487528831951574991849133968937192491819500147190153401996009728 (-577281260460059678001/125000000000000000000:ℚ) true)
private def leaf_adv350Common_24_1 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 748400567361785501766624482629424095707158394596405603677316552983318434385816554711922436808563905598022248654483539264976469334533546822910889092294175701362475279233644335764163642465120744234983895459442336263234218251877490773373843138642176 (-1134714347045302208709/250000000000000000000:ℚ) true)
private def leaf_adv350Common_24_2 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 690501494773942337214187689067929264943573722856375034025017675542754896525372054274666100127756786897121355233542522570939183913525183660576438291217578485224584804481785985166451896766180675185169586509796304425644745447855040709596760421531907 (-22753719705707911371/5000000000000000000:ℚ) true)
private def leaf_adv350Common_24_3 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 1931409760119175395565409677875780654699481350810179621143809512116482561559077211499792980769865649003796486968941858052159704575904500815771299377969120889417614310583397915556609149618623463696773374825882740145321497451803090224755715802759429 (-1146584727927320259879/250000000000000000000:ℚ) true)
private def leaf_adv350Common_24_4 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 723408797173488897809603556919891499682736381684386572561100859279393485580971920122538911453651178512237066059055292563425728478896278419359010323252823914820485273404260551370176654576589544147816632002137178573947909933285847470993256037863680 (-2243110287886526004537/500000000000000000000:ℚ) true)
private def leaf_adv350Common_24_5 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 1738396138045397659418038799225396994949004342176316417462642637227064610794157427947581074529267623870888354354876855409087899609809885669706660898405569905153110659351134459719529634651868582542345008665489507611135544014534404775807937022099712 (-71661432424241087523/15625000000000000000:ℚ) true)
private def leaf_adv350Common_24_6 : ReplayLeaf 24 9 := (decodeReplayLeaf 14 48994999089422836836253076588489577866310772415490290067962278846024304283485603060107700033129009817280141911175119206878540357612756801810995485593985193377422336461211892780925992756129263567309337902162532991239 (-71996595042305344173/15625000000000000000:ℚ) true)

private def tree_adv350Common_24 : ChartTree 24 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv350Common_24_0)
        (.leaf leaf_adv350Common_24_1))
      (.split 0 true
        (.leaf leaf_adv350Common_24_2)
        (.leaf leaf_adv350Common_24_3)))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv350Common_24_4)
        (.leaf leaf_adv350Common_24_5))
      (.leaf leaf_adv350Common_24_6))

private theorem support_adv350Common_24 : ∀ j, ((model_adv350Common_24.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_24_0_valid : leaf_adv350Common_24_0.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_24_0 (by decide +kernel)
private theorem leaf_adv350Common_24_1_valid : leaf_adv350Common_24_1.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_24_1 (by decide +kernel)
private theorem leaf_adv350Common_24_2_valid : leaf_adv350Common_24_2.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_24_2 (by decide +kernel)
private theorem leaf_adv350Common_24_3_valid : leaf_adv350Common_24_3.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_24_3 (by decide +kernel)
private theorem leaf_adv350Common_24_4_valid : leaf_adv350Common_24_4.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_24_4 (by decide +kernel)
private theorem leaf_adv350Common_24_5_valid : leaf_adv350Common_24_5.Valid model_adv350Common_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_24_5 (by decide +kernel)
private theorem leaf_adv350Common_24_6_valid : leaf_adv350Common_24_6.Valid model_adv350Common_24 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_24) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_adv350Common_24_6 (by decide +kernel)

private theorem valid_adv350Common_24 : tree_adv350Common_24.Valid model_adv350Common_24 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_24_0_valid,leaf_adv350Common_24_1_valid⟩,⟨leaf_adv350Common_24_2_valid,leaf_adv350Common_24_3_valid⟩⟩,⟨⟨leaf_adv350Common_24_4_valid,leaf_adv350Common_24_5_valid⟩,leaf_adv350Common_24_6_valid⟩⟩

theorem middlePrimal_replay_adv350Common_24 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_24.orders model_adv350Common_24.signs := by
    simpa only [model_adv350Common_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_24.orders model_adv350Common_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_24.orders model_adv350Common_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_24.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_24_0_valid
    · exact cap_adv350Common_23_0_valid
    · exact cap_adv350Common_23_1_valid
    · exact cap_adv350Common_23_3_valid
    · exact cap_adv350Common_23_7_valid
    · exact cap_adv350Common_23_4_valid
    · exact cap_adv350Common_23_2_valid
    · exact cap_adv350Common_24_7_valid
    · exact cap_adv350Common_23_8_valid
  have hExtra : model_adv350Common_24.extra.eval (chartPoint p X)≤model_adv350Common_24.extra.bound := by
    simp only [model_adv350Common_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_24.signs i (model_adv350Common_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_24 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_24 valid_adv350Common_24
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_23 p ha hb X h
  · exact middlePrimal_replay_adv350Common_24 p ha hb X h

#print axioms solution
