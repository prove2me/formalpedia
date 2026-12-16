-- Prove2me | solution 1 for Family088.sharp_factor_cap
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-16T01:17:52.797123+00:00
-- url     : https://prove2.me/submissions/ce66f2f5-1051-40bc-b48c-0119247957af

import Mathlib

/-
MIT License

Copyright (c) 2026 Alexander Richard Towell

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Files under source/ retain OpenAI's Apache-2.0 license, included there.

-/

/-! Bounded maximum recurrences: finite windows propagate multiplicative periods.
Alexander Richard Towell, with substantial OpenAI Codex assistance. MIT.
-/
namespace Towell088Max

def step (weight M : ℕ → ℚ) (D n : ℕ) : ℚ :=
  ((List.range D).map fun j => weight (j + 1) * M (n - (j + 1))).foldr max 0

lemma fold_max_scale (xs : List ℚ) (k : ℚ) (hk : 0 ≤ k) :
    (xs.map (k * ·)).foldr max 0 = k * xs.foldr max 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih, mul_max_of_nonneg _ _ hk]

theorem window_periodicity (weight M : ℕ → ℚ) (B D P : ℕ) (k : ℚ)
    (hk : 0 ≤ k)
    (hrec : ∀ n, B + D ≤ n → M n = step weight M D n)
    (hwindow : ∀ n, B ≤ n → n < B + D → M (n + P) = k * M n) :
    ∀ n, B ≤ n → M (n + P) = k * M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hsmall : n < B + D
      · exact hwindow n hn hsmall
      · have hlarge : B + D ≤ n := by omega
        rw [hrec (n + P) (by omega), hrec n hlarge]
        unfold step
        have hmap :
            (List.range D).map (fun j => weight (j + 1) * M (n + P - (j + 1))) =
            ((List.range D).map (fun j => weight (j + 1) * M (n - (j + 1)))).map
              (k * ·) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro j hj
          have hjD : j < D := List.mem_range.mp hj
          have hbase : B ≤ n - (j + 1) := by omega
          have hlt : n - (j + 1) < n := by omega
          have hsub : n + P - (j + 1) = (n - (j + 1)) + P := by omega
          dsimp only [Function.comp_apply]
          rw [hsub, ih (n - (j + 1)) hlt hbase]
          ring
        rw [hmap, fold_max_scale _ _ hk]

end Towell088Max

namespace Towell088Max

def boundedStep (weight M : ℕ → ℚ) (D n : ℕ) : ℚ :=
  ((List.range D).map fun j =>
    if j + 1 ≤ n then weight (j + 1) * M (n - (j + 1)) else 0).foldr max 0

lemma boundedStep_eq_step (weight M : ℕ → ℚ) (D n : ℕ) (hn : D ≤ n) :
    boundedStep weight M D n = step weight M D n := by
  unfold boundedStep step
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjD : j < D := List.mem_range.mp hj
  simp only [if_pos (show j + 1 ≤ n by omega)]

/-- A table satisfying the finite recurrence is forced by the initial values. -/
theorem prefix_agreement (weight M V : ℕ → ℚ) (D N : ℕ)
    (hzero : M 0 = V 0) (hone : M 1 = V 1)
    (hrec : ∀ n, 2 ≤ n → M n = boundedStep weight M D n)
    (htable : ∀ n, 2 ≤ n → n ≤ N → V n = boundedStep weight V D n) :
    ∀ n, n ≤ N → M n = V n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · simpa [h0] using hzero
      by_cases h1 : n = 1
      · simpa [h1] using hone
      have h2 : 2 ≤ n := by omega
      rw [hrec n h2, htable n h2 hn]
      unfold boundedStep
      congr 1
      apply List.map_congr_left
      intro j hj
      split_ifs with hjn
      · rw [ih (n - (j + 1)) (by omega) (by omega)]
      · rfl

end Towell088Max


namespace Towell088Max

def simplexWeight (d : ℕ) : ℚ :=
  if 2 ≤ d then ((d + 1) * d ^ d : ℕ) / (Nat.factorial d : ℚ) else 0

/-- Exact finite table copied structurally from the pinned rational certificate.
Index1 is zero for the unreachable selection size; lookup outside the array is
zero and is never used as a mathematical extension of the optimizer. -/
def values : Array ℚ := #[
  (1 : ℚ) / 1,
  (0 : ℚ) / 1,
  (6 : ℚ) / 1,
  (18 : ℚ) / 1,
  (160 : ℚ) / 3,
  (625 : ℚ) / 4,
  (2268 : ℚ) / 5,
  (117649 : ℚ) / 90,
  (131072 : ℚ) / 35,
  (4782969 : ℚ) / 448,
  (17187500 : ℚ) / 567,
  (25937424601 : ℚ) / 302400,
  (465813504 : ℚ) / 1925,
  (23298085122481 : ℚ) / 34214400,
  (110730297608 : ℚ) / 57915,
  (4805419921875 : ℚ) / 896896,
  (9570149208162304 : ℚ) / 638512875,
  (48661191875666868481 : ℚ) / 1162377216000,
  (1738636226577036 : ℚ) / 14889875,
  (104127350297911241532841 : ℚ) / 320118685286400,
  (295410156250000 : ℚ) / 321489,
  (4457994853296875 : ℚ) / 1714608,
  (672749994932560009201 : ℚ) / 91445760000,
  (635627243167488 : ℚ) / 30625,
  (216982220508758016 : ℚ) / 3705625,
  (87228030698568864 : ℚ) / 529375,
  (542800770374370512771595361 : ℚ) / 1170625167360000,
  (24805806724123444820437 : ℚ) / 19053144000,
  (12261198808356250521664 : ℚ) / 3354147225,
  (3351635034521484375 : ℚ) / 327184,
  (23092060625553131103515625 : ℚ) / 804422434816,
  (3942779977728000000000 : ℚ) / 49098049,
  (91587755866489574258136806588416 : ℚ) / 407698691540765625,
  (17449402268886407318558803753801 : ℚ) / 27653197824000000,
  (9540818109952669221396 : ℚ) / 5359375,
  (26916704852518876741632 : ℚ) / 5359375,
  (101073248440885234121048064 : ℚ) / 7133328125,
  (40631994626719930325139456 : ℚ) / 1019046875,
  (7056410014866816666030739693 : ℚ) / 62889750000,
  (12646218552730347184269489080961456410641 : ℚ) / 40052237726121984000000,
  (577927796590439581296714608196944197 : ℚ) / 651891890073600000,
  (26411099624699198056703414717449 : ℚ) / 10610219565000,
  (1357686193080142577550859971379712 : ℚ) / 194255436535875,
  (114545538532704727998046875 : ℚ) / 5848414,
  (328694158484566211700439453125 : ℚ) / 5988775936,
  (110967048167178290896117687225341796875 : ℚ) / 721483264096731136,
  (404021992256700920379220230144 : ℚ) / 937890625,
  (1139833145771420109196700418048 : ℚ) / 937890625,
  (47081284016911287767785758844256256 : ℚ) / 13731656640625,
  (18926931791581582771389069288013824 : ℚ) / 1961665234375,
  (7608729339550472140114297750250496 : ℚ) / 280237890625,
  (164400841185494513395503358052498933338333 : ℚ) / 2151735062400000000,
  (294632676319010105335586872991323185304149065116720321 : ℚ) / 1370363282456628009369600000000,
  (13464610999611946006608897519317004568532667192757 : ℚ) / 22304089883734179840000000,
  (615328047234567908889693453060468723172870969 : ℚ) / 363022296284736000000,
  (28120278092283454887477926644740144236173 : ℚ) / 5908566020259375,
  (150336996218036737807278944387209872133328896 : ℚ) / 11250303606975200625,
  (422788719046500872413747350382812500 : ℚ) / 11290363227,
  (11233457404631831758139133453369140625 : ℚ) / 107049369856,
  (48268151964284362192816149724473065472 : ℚ) / 164130859375,
  (21931097880736642212264622648541996881281024 : ℚ) / 26433439033203125,
  (8816420417805614772606773312348504557879296 : ℚ) / 3776205576171875,
  (3544248874643611212441019995543500419497984 : ℚ) / 539457939453125,
  (4274421870822857348283087309364972266796658 : ℚ) / 231196259765625,
  (3830224792147131369362629348887201408953937846517364173 : ℚ) / 73620324118978560000000000,
  (6864377172744689378196133203444067624537070830997366604446306636401 : ℚ) / 46886157491284053363775242240000000000,
  (313699653210053104920855414996801091446528442092013580781070117 : ℚ) / 763121052918034722717696000000000,
  (14335965222720972632921445742064854276622287212730774154089 : ℚ) / 12420590054004471398400000000,
  (655148632661857557083096008666104616701036234895705213 : ℚ) / 202158041243562360000000,
  (239520520152174572921913305377143773776637086844168 : ℚ) / 26322661620255515625,
  (16646860332715978434877462860667830330079134509826080768 : ℚ) / 651561333397968744196875,
  (9363104137064827918681176283682056170612500000 : ℚ) / 130776277258341,
  (10215801550392909410089295651155108058426585798148096 : ℚ) / 50884370138916015625,
  (4106807687555177408102124290758743377265725678813184 : ℚ) / 7269195734130859375,
  (1650958987345797290080839917458182314831825847975936 : ℚ) / 1038456533447265625,
  (663694476407410181565297761171076582153124706156544 : ℚ) / 148350933349609375,
  (49792922297912707801714181535533618316401192004725734249 : ℚ) / 3955120655062500000000,
  (89236903245680961916549731644772879118981920802965765857801986273213 : ℚ) / 2518875217536380043264000000000000,
  (159926843683421236926752957776002771153245608592522254377939889030122675218030881 : ℚ) / 1604181746869789115409551648096256000000000000,
  (7308601223380587317780522075117038640837187080239560342063653364472194000277 : ℚ) / 26109728952958807216952338022400000000000,
  (334000538071880508128565090274366646383204977031589018460246568731974809 : ℚ) / 424963036343730586213416960000000000,
  (15263708611632993299871298322158324216226321346839725273677975193453 : ℚ) / 6916716086323740009984000000000,
  (697546183385786120441491052169564531820851052423011856505067601 : ℚ) / 112576759217508789225000000,
  (2040167575359480916001058342245085903945480826435758781473088 : ℚ) / 117267457518238322109375,
  (1843311798880450191030891509573715890081311438464105123760885202944 : ℚ) / 37735174623743359820162015625,
  (207355861526376883804974774551925102764258989728980000000 : ℚ) / 1514781619483363803,
  (769038990855837495366260485214266677542643968963442055839744 : ℚ) / 1999028826885986328125,
  (309157849640781068240207554934454326185090883923750133170176 : ℚ) / 285575546697998046875,
  (124283134055590118673078597112691911317737375243795432685504 : ℚ) / 40796506671142578125,
  (1160079742193852504915146511382047428546764970438554956151425821551769 : ℚ) / 135322080140570400000000000000,
  (2079048967884476080047788451088036024992192911702789306913218557391594777834401453 : ℚ) / 86181804242876721352251801600000000000000,
  (3725989217506060809913745704292352543926459628485989232909583897978821195955532381542525335761 : ℚ) / 54886115960101712710268563908624541286400000000000000,
  (170276413428589697120450329919529275484919265524702607986849661752307483688862362892927237 : ℚ) / 893328710288113813643694074033602560000000000000,
  (7781572966953128091804496917339648270495553342966337428959448249305351302801771581129 : ℚ) / 14539855310678935768940333236224000000000000,
  (355615182518571761166252649731538510843472922303602465685074119930311517174316893 : ℚ) / 236651290863914970197596569600000000000,
  (16251490357383786913140565877980214436127826013640443940685783095441269838081 : ℚ) / 3851746270571532718059840000000000,
  (742687466169544636476173428442355141233500222833078003639603136720082677 : ℚ) / 62691182789250206999671875000,
  (17377566368442083801014895344597652386108368716760720289678036221751808 : ℚ) / 522426523243751724997265625,
  (204110464074370090865871069176657941723142230900064938779440490751512597757952 : ℚ) / 2185432638334096683984683134921875,
  (144009901230277370693834194851290660008236137198979318352466310856704 : ℚ) / 549732927393646240234375,
  (57892762162536163966882571788467302083372504114075204758430748246016 : ℚ) / 78533275341949462890625,
  (15081036648520082563896904647966616571107944615701214429968535680172997 : ℚ) / 7269937488797607421875000,
  (27027636582498189040621249864144468324898507852136260989871841246090732111847218889 : ℚ) / 4629963778761531893760000000000000000,
  (48437859827578790528878694155800583071043975170317860027824590673724675547421920960052829364893 : ℚ) / 2948658723087481295034484040663040000000000000000,
  (86808413954902578113899124146033582025796522106191700214004730205740649831517648547259748010923363334343041 : ℚ) / 1877895525905304039354212752995243505389404160000000000000000,
  (3967114374410049586783601717753113079109930457000487521330402430563842122203601793675815735929765914997 : ℚ) / 30564705825281641265530806526615291428864000000000000000,
  (181295749370871007864135054374723686208785853725029750558438661501799446630705145366191622993261049 : ℚ) / 497472425541693379972832137477462425600000000000000,
  (8285152793164302140308241244324402198173222185647133048407973677010155086790679725077412371533 : ℚ) / 8096881926134332356328648070922240000000000000,
  (378628605713506635586960125681652313552027805682378480344527547148289216508289545922998961 : ℚ) / 131785187599842649028786589696000000000000,
  (17303195806217778895827985630829605369693193092504332933244010209353339204385991361637 : ℚ) / 2144941204424522282369573400000000000,
  (790750039987356820988912078196573814050137998979240810093190024077164113601685929 : ℚ) / 34911152415763709022942275390625,
  (148017161206181824507542708765251674133223922534331662723114840102737044842467328 : ℚ) / 2327410161050913934862818359375,
  (22601212431861992406711905900088489413820259568477244377573745812640561525899218508578816 : ℚ) / 126569331249119209452972923759000390625,
  (10840973032715364310892162112381506388907803771107586590554021936620998547456 : ℚ) / 21596650719036102294921875,
  (351359275572476457528076248233878088223680602077771392868333936199179517454013845557 : ℚ) / 248736549216716859375000000000000,
  (629692177758524276875423024025407579923571677214132180361719678758420782116484972480686781743609 : ℚ) / 158411432712058556825862144000000000000000000,
  (1128509381413733515480688613898436566335354787380492102782061492674628447809729431114376724142003723346459533 : ℚ) / 100886589015204320020827850760861515776000000000000000000,
  (2022469817668887781227184145748321431421818724836017081968866028646926508059254386868297237953994643575312052930155004721 : ℚ) / 64251068681534434524080776816080459390795229691904000000000000000000,
  (92426168385623295819216512865200359523833927173749595617271741011552011787569848864830968751236827470116539779747557 : ℚ) / 1045753070988516186915377226824226227063724441600000000000000000,
  (4223843801186533943947938862509059887676152377421609906134670281103276859957030109454285468381466522628771542569 : ℚ) / 17020720556453713979742467884508890414448640000000000000000,
  (193028195027903129490140221157869385833323680839547112288364588306802163009112438627839428419233958982733373 : ℚ) / 277029956973530500972370896557761888256000000000000000,
  (8821321485719573500365028133068281695196252755317454505021030729380428273063144572677245122484520742241 : ℚ) / 4508951122616056330930515894494822400000000000000,
  (403131328784218066767566331545754274469209331875970794710041477595041506269423538645085173109661397 : ℚ) / 73387876344662375177905532136960000000000000,
  (18422961742230693788420908446893363678108866680623217881996392763125823416636872715194059269849 : ℚ) / 1194464133213905845994556187125000000000,
  (6735383635487532411183924252834798950439340958495456547347533967704697527367092591439689064 : ℚ) / 155529184012227323697207836865234375,
  (1260768023957832744390817860180522160445547721748590970054460457333646636213296054342811648 : ℚ) / 10368612267481821579813855791015625,
  (18270682329768775791459964908161660587631391308044112429153364682357334907608719968964 : ℚ) / 53451710529614353179931640625,
  (8185998310860815599380499312330298539006431803783718344702355823859470167514304642248928162666917 : ℚ) / 8510371789520437313400000000000000000000,
  (14670621958378535701248951980679675362359612235946397336166799404770169821526482604486897413846048403503973929 : ℚ) / 5419952123383456286662777739673600000000000000000000,
  (26292107629695541155953393894728178608483643422868222065595258372410044604770307029287864093401930366479056688092015061373 : ℚ) / 3451774111201806686920612417072420245366374400000000000000000000,
  (47119673969698375120395384870783522671987360747796916273802816305657208828221899375486009413133307297405542050439045918103574418232801 : ℚ) / 2198311764297491756580709330296103269780424306770680217600000000000000000000,
  (2153352738593013854015777845370489230459447596016531081574848710984184863383706238043328079412021345149347969061783770291605528917 : ℚ) / 35779813872029488225597482589454805823249093534679040000000000000000000
]

def tableValue (n : ℕ) : ℚ := values[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem table_recurrence (n : ℕ) (hn : 2 ≤ n) (hbound : n ≤ 131) :
    tableValue n = boundedStep simplexWeight tableValue 19 n := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem table_window (n : ℕ) (hn : 100 ≤ n) (hbound : n < 119) :
    tableValue (n + 13) = simplexWeight 13 * tableValue n := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
theorem table_boundary : tableValue 112 > simplexWeight 13 * tableValue 99 := by
  decide +kernel

theorem capped_recurrence_periodicity (M : ℕ → ℚ)
    (hzero : M 0 = 1) (hone : M 1 = 0)
    (hrec : ∀ n, 2 ≤ n → M n = boundedStep simplexWeight M 19 n) :
    ∀ n, 100 ≤ n → M (n + 13) = simplexWeight 13 * M n := by
  have hprefix : ∀ n, n ≤ 131 → M n = tableValue n :=
    prefix_agreement simplexWeight M tableValue 19 131
      (by simpa [tableValue, values] using hzero)
      (by simpa [tableValue, values] using hone) hrec table_recurrence
  apply window_periodicity simplexWeight M 100 19 13 (simplexWeight 13)
    (by norm_num [simplexWeight])
  · intro n hn
    rw [hrec n (by omega), boundedStep_eq_step _ _ _ _ (by omega)]
  · intro n hn hbound
    rw [hprefix (n + 13) (by omega), hprefix n (by omega)]
    exact table_window n hn hbound

end Towell088Max


namespace Towell088Max

/-- A concrete total sequence computing the cap19 maximum recurrence.
The value at1 is the zero sentinel for an unreachable partition size. -/
def cappedValue (n : ℕ) : ℚ :=
  if _hn0 : n = 0 then 1 else
  if _hn1 : n = 1 then 0 else
  ((List.range 19).map fun j =>
    if _hj : j + 1 ≤ n then
      simplexWeight (j + 1) * cappedValue (n - (j + 1)) else 0).foldr max 0
termination_by n
decreasing_by omega

theorem cappedValue_zero : cappedValue 0 = 1 := by rw [cappedValue]; rfl

theorem cappedValue_one : cappedValue 1 = 0 := by rw [cappedValue]; rfl

theorem cappedValue_recurrence (n : ℕ) (hn : 2 ≤ n) :
    cappedValue n = boundedStep simplexWeight cappedValue 19 n := by
  rw [cappedValue]
  simp only [dif_neg (show n ≠ 0 by omega), dif_neg (show n ≠ 1 by omega)]
  rfl

theorem cappedValue_agrees (n : ℕ) (hn : n ≤ 131) :
    cappedValue n = tableValue n :=
  prefix_agreement simplexWeight cappedValue tableValue 19 131
    (by simpa [tableValue, values] using cappedValue_zero)
    (by simpa [tableValue, values] using cappedValue_one)
    cappedValue_recurrence table_recurrence n hn

/-- Unconditional period theorem for the defined cap19 recurrence sequence. -/
theorem cappedValue_periodicity (n : ℕ) (hn : 100 ≤ n) :
    cappedValue (n + 13) = simplexWeight 13 * cappedValue n :=
  capped_recurrence_periodicity cappedValue cappedValue_zero cappedValue_one
    cappedValue_recurrence n hn

theorem cappedValue_boundary : cappedValue 112 > simplexWeight 13 * cappedValue 99 := by
  rw [cappedValue_agrees 112 (by omega), cappedValue_agrees 99 (by omega)]
  exact table_boundary

/-- The starting point100 is minimal for a period identity valid at every later index. -/
theorem no_earlier_uniform_cutoff (B : ℕ) (hB : B < 100) :
    ¬ (∀ n, B ≤ n → cappedValue (n + 13) = simplexWeight 13 * cappedValue n) := by
  intro h
  have h99 := h 99 (by omega)
  have hstrict := cappedValue_boundary
  change cappedValue 112 = simplexWeight 13 * cappedValue 99 at h99
  linarith

end Towell088Max

/-
Copyright (c) 2026 Alexander Richard Towell. SPDX-License-Identifier: MIT.
OpenAI Codex assisted with the Lean proof.
-/

namespace Towell088MaxFactor

def weight (n : ℕ) : ℚ := ((n : ℚ) + 1) * (n : ℚ) ^ n / (n.factorial : ℚ)

theorem weight_pos (n : ℕ) (hn : 0 < n) : 0 < weight n := by
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  have hf : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold weight
  positivity

def rho (n : ℕ) : ℚ :=
  (((n : ℚ) + 2) / ((n : ℚ) + 1)) * ((((n : ℚ) + 1) / (n : ℚ)) ^ n)

theorem rho_pos (n : ℕ) (hn : 0 < n) : 0 < rho n := by
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  unfold rho
  positivity

theorem weight_succ (n : ℕ) (hn : 0 < n) : weight (n + 1) = weight n * rho n := by
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  have hf : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [weight, rho, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_pow, pow_succ]
  field_simp
  ring

def evenRatio (m : ℕ) : ℚ :=
  ((m : ℚ) + 1) ^ 2 * ((2 * m).factorial : ℚ) /
    ((2 * (m : ℚ) + 1) * 4 ^ m * (m.factorial : ℚ) ^ 2)

theorem evenRatio_pos (m : ℕ) : 0 < evenRatio m := by
  have hf (n : ℕ) : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold evenRatio
  positivity

theorem evenRatio_weight (m : ℕ) (hm : 0 < m) :
    weight m ^ 2 / weight (2 * m) = evenRatio m := by
  have h : (0 : ℚ) < m := by exact_mod_cast hm
  have hf (n : ℕ) : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [weight, evenRatio, Nat.cast_mul, Nat.cast_ofNat]
  have hp : (2 * (m : ℚ)) ^ (2 * m) = 4 ^ m * ((m : ℚ) ^ m) ^ 2 := by
    calc
      _ = ((2 * (m : ℚ)) ^ 2) ^ m := by rw [pow_mul]
      _ = (4 * (m : ℚ) ^ 2) ^ m := by norm_num [mul_pow]
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
  rw [hp]
  field_simp

theorem evenRatio_step (m : ℕ) :
    evenRatio (m + 1) = evenRatio m *
      (((m : ℚ) + 2) ^ 2 * (2 * (m : ℚ) + 1) ^ 2 /
        (2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 1) ^ 3)) := by
  have hf (n : ℕ) : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfact : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  unfold evenRatio
  rw [hfact]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  field_simp
  ring

theorem evenRatio_lt_succ (m : ℕ) (hm : 1 ≤ m) : evenRatio m < evenRatio (m + 1) := by
  rw [evenRatio_step]
  conv_lhs => rw [← mul_one (evenRatio m)]
  apply mul_lt_mul_of_pos_left _ (evenRatio_pos m)
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  apply (one_lt_div (by positivity)).mpr
  have polynomial : 0 < 2 * ((m : ℚ) - 1) ^ 3 + 9 * ((m : ℚ) - 1) ^ 2 +
      10 * ((m : ℚ) - 1) + 1 := by have := sub_nonneg.mpr hm'; positivity
  nlinarith only [polynomial]

theorem evenRatio_gt_one (m : ℕ) (hm : 10 ≤ m) : 1 < evenRatio m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [evenRatio, Nat.factorial]
  | succ n hn ih => exact ih.trans (evenRatio_lt_succ n (by omega))

theorem weight_even_split (m : ℕ) (hm : 10 ≤ m) :
    weight (2 * m) < weight m * weight m := by
  have h := evenRatio_gt_one m hm
  rw [← evenRatio_weight m (by omega)] at h
  have hpos := weight_pos (2 * m) (by omega)
  exact (one_lt_div hpos).mp h |>.trans_eq (pow_two _)

private theorem rho_double_formula (m : ℕ) (hm : 0 < m) :
    rho m / rho (2 * m) =
      (((m : ℚ) + 2) * (2 * (m : ℚ) + 1) / (2 * ((m : ℚ) + 1) ^ 2)) *
        (1 - 1 / (2 * (m : ℚ) + 1) ^ 2) ^ m := by
  have h : (0 : ℚ) < m := by exact_mod_cast hm
  have hunit :
      (((m : ℚ) + 1) / (m : ℚ)) / (((2 * (m : ℚ) + 1) / (2 * (m : ℚ))) ^ 2) =
        1 - 1 / (2 * (m : ℚ) + 1) ^ 2 := by
    field_simp
    ring
  have hpower :
      (((m : ℚ) + 1) / (m : ℚ)) ^ m / (((2 * (m : ℚ) + 1) / (2 * (m : ℚ))) ^ (2 * m)) =
        (1 - 1 / (2 * (m : ℚ) + 1) ^ 2) ^ m := by
    rw [pow_mul, ← div_pow, hunit]
  have hfactor :
      (((m : ℚ) + 2) / ((m : ℚ) + 1)) / ((2 * (m : ℚ) + 2) / (2 * (m : ℚ) + 1)) =
        ((m : ℚ) + 2) * (2 * (m : ℚ) + 1) / (2 * ((m : ℚ) + 1) ^ 2) := by
    field_simp
  simp only [rho, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_comm, hfactor, hpower]

/-- The doubled-index comparison suffices for the odd split. A single
Bernoulli inequality proves it over the rationals. -/
theorem rho_double_lt (m : ℕ) (hm : 2 ≤ m) : rho (2 * m) < rho m := by
  have hm0 : 0 < m := by omega
  apply (one_lt_div (rho_pos _ (by omega))).mp
  rw [rho_double_formula m hm0]
  let x : ℚ := m
  have hx : 2 ≤ x := by change (2 : ℚ) ≤ (m : ℚ); exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hsmall : 1 ≤ (2 * x + 1) ^ 2 := by nlinarith only [hx, sq_nonneg x]
  have hdiv : 1 / (2 * x + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsmall
  have hneg : (-2 : ℚ) ≤ -(1 / (2 * x + 1) ^ 2) := by linarith
  have hbern : 1 - x / (2 * x + 1) ^ 2 ≤ (1 - 1 / (2 * x + 1) ^ 2) ^ m := by
    calc
      _ = 1 + x * -(1 / (2 * x + 1) ^ 2) := by ring
      _ ≤ _ := by simpa only [sub_eq_add_neg] using one_add_mul_le_pow hneg m
  let a : ℚ := (x + 2) * (2 * x + 1) / (2 * (x + 1) ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  change 1 < a * (1 - 1 / (2 * x + 1) ^ 2) ^ m
  have hp : 0 < x * (2 * x + 1) * (x - 1) := by positivity
  have hstrict : 1 < a * (1 - x / (2 * x + 1) ^ 2) := by
    dsimp [a]
    field_simp (disch := positivity)
    nlinarith only [hp]
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left hbern ha.le)

theorem weight_odd_split (m : ℕ) (hm : 10 ≤ m) :
    weight (2 * m + 1) < weight m * weight (m + 1) := by
  rw [weight_succ (2 * m) (by omega), weight_succ m (by omega), ← mul_assoc]
  have hpos := weight_pos (2 * m) (by omega)
  calc
    _ < weight (2 * m) * rho m :=
      mul_lt_mul_of_pos_left (rho_double_lt m (by omega)) hpos
    _ < _ := mul_lt_mul_of_pos_right (weight_even_split m hm) (rho_pos m (by omega))

/-- Every admissible factor of dimension at least twenty can be replaced by
two positive, strictly smaller factors with a strictly larger product. -/
theorem weight_split (d : ℕ) (hd : 20 ≤ d) :
    weight d < weight (d / 2) * weight (d - d / 2) := by
  let m := d / 2
  have hm : 10 ≤ m := by dsimp [m]; omega
  by_cases h : d % 2 = 0
  · have he : d = 2 * m := by dsimp [m]; omega
    have hdiff : d - d / 2 = m := by dsimp [m]; omega
    change weight d < weight m * weight (d - d / 2)
    rw [hdiff, he]
    exact weight_even_split m hm
  · have he : d = 2 * m + 1 := by dsimp [m]; omega
    have hdiff : d - d / 2 = m + 1 := by dsimp [m]; omega
    change weight d < weight m * weight (d - d / 2)
    rw [hdiff, he]
    exact weight_odd_split m hm

theorem weight_nineteen_control : weight 9 * weight 10 < weight 19 := by
  norm_num [weight, Nat.factorial]

end Towell088MaxFactor

/-
Copyright (c) 2026 Alexander Richard Towell. SPDX-License-Identifier: MIT.
OpenAI Codex assisted with the Lean proof.
-/

namespace Towell088Max

theorem simplexWeight_eq_weight (d : ℕ) (hd : 2 ≤ d) :
    simplexWeight d = Towell088MaxFactor.weight d := by
  simp [simplexWeight, Towell088MaxFactor.weight, hd]

theorem simplexWeight_pos (d : ℕ) (hd : 2 ≤ d) : 0 < simplexWeight d := by
  rw [simplexWeight_eq_weight d hd]
  exact Towell088MaxFactor.weight_pos d (by omega)

theorem simplexWeight_split (d : ℕ) (hd : 20 ≤ d) :
    simplexWeight d < simplexWeight (d / 2) * simplexWeight (d - d / 2) := by
  rw [simplexWeight_eq_weight d (by omega), simplexWeight_eq_weight (d / 2) (by omega),
    simplexWeight_eq_weight (d - d / 2) (by omega)]
  exact Towell088MaxFactor.weight_split d hd

private theorem zero_le_foldMax (xs : List ℚ) : 0 ≤ xs.foldr max 0 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right x _)

private theorem le_foldMax {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private theorem foldMax_mem {xs : List ℚ} (h : 0 < xs.foldr max 0) :
    xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change 0 < max x (xs.foldr max 0) at h
    change max x (xs.foldr max 0) ∈ x :: xs
    rcases le_total x (xs.foldr max 0) with hl | hr
    · rw [max_eq_right hl] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)
    · rw [max_eq_left hr]
      exact List.mem_cons_self ..

theorem cappedValue_nonneg (n : ℕ) : 0 ≤ cappedValue n := by
  by_cases hn : 2 ≤ n
  · rw [cappedValue_recurrence n hn]
    exact zero_le_foldMax _
  · interval_cases n
    · simp [cappedValue_zero]
    · simp [cappedValue_one]

private theorem le_cappedValue_small {d n : ℕ} (hd : 2 ≤ d) (hcap : d ≤ 19) (hdn : d ≤ n) :
    simplexWeight d * cappedValue (n - d) ≤ cappedValue n := by
  rw [cappedValue_recurrence n (hd.trans hdn), boundedStep]
  apply le_foldMax
  apply List.mem_map.mpr
  refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
  have he : d - 1 + 1 = d := by omega
  rw [he, if_pos hdn]

private theorem cappedValue_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cappedValue n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : 4 ≤ n
    · have h2 := simplexWeight_pos 2 (le_refl _)
      exact (mul_pos h2 (ih (n - 2) (by omega) (by omega))).trans_le
        (le_cappedValue_small (by decide : 2 ≤ 2) (by decide) (by omega))
    · have h := le_cappedValue_small hn (by omega : n ≤ 19) (le_refl n)
      rw [Nat.sub_self, cappedValue_zero, mul_one] at h
      exact (simplexWeight_pos n hn).trans_le h

/-- Every admissible factor is allowed in this inequality even though the
defining recurrence uses only factors through dimension nineteen. -/
theorem weight_mul_cappedValue_le (d n : ℕ) (hd : 2 ≤ d) (hdn : d ≤ n) :
    simplexWeight d * cappedValue (n - d) ≤ cappedValue n := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases hcap : d ≤ 19
    · exact le_cappedValue_small hd hcap hdn
    · let a := d / 2
      let b := d - a
      have hlarge : 20 ≤ d := by omega
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hb : 2 ≤ b := by dsimp [a, b]; omega
      have han : a ≤ n := by dsimp [a]; omega
      have hbn : b ≤ n - a := by dsimp [a, b]; omega
      have hal : a < d := by dsimp [a]; omega
      have hbl : b < d := by dsimp [a, b]; omega
      have hsub : n - a - b = n - d := by dsimp [a, b]; omega
      calc
        _ ≤ (simplexWeight a * simplexWeight b) * cappedValue (n - d) :=
          mul_le_mul_of_nonneg_right (simplexWeight_split d hlarge).le (cappedValue_nonneg _)
        _ = simplexWeight a * (simplexWeight b * cappedValue (n - a - b)) := by rw [hsub, mul_assoc]
        _ ≤ simplexWeight a * cappedValue (n - a) :=
          mul_le_mul_of_nonneg_left (ih b hbl (n - a) hb hbn) (simplexWeight_pos a ha).le
        _ ≤ _ := ih a hal n ha han

theorem admissible_product_le (parts : List ℕ) (hp : ∀ d ∈ parts, 2 ≤ d) :
    (parts.map simplexWeight).prod ≤ cappedValue parts.sum := by
  induction parts with
  | nil => simp [cappedValue_zero]
  | cons d parts ih =>
    have hd := hp d (List.mem_cons_self ..)
    have hs := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      _ ≤ simplexWeight d * cappedValue parts.sum :=
        mul_le_mul_of_nonneg_left hs (simplexWeight_pos d hd).le
      _ ≤ _ := by
        simpa only [Nat.add_sub_cancel_left] using
          weight_mul_cappedValue_le d (d + parts.sum) hd (Nat.le_add_right ..)

/-- The cap19 maximum has an admissible witness of each size other than one. -/
theorem cappedValue_attained (n : ℕ) (hn : n ≠ 1) :
    ∃ parts : List ℕ, parts.sum = n ∧ (∀ d ∈ parts, 2 ≤ d) ∧
      (parts.map simplexWeight).prod = cappedValue n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hzero : n = 0
    · subst n
      exact ⟨[], rfl, by simp, by simp [cappedValue_zero]⟩
    · have hn2 : 2 ≤ n := by omega
      have hpos := cappedValue_pos hn2
      have hrec := cappedValue_recurrence n hn2
      unfold boundedStep at hrec
      have hmem := foldMax_mem (hrec ▸ hpos)
      rw [← hrec] at hmem
      obtain ⟨j, _, hterm⟩ := List.mem_map.mp hmem
      have hjn : j + 1 ≤ n := by
        by_contra h
        simp only [if_neg h] at hterm
        rw [← hterm] at hpos
        exact lt_irrefl 0 hpos
      rw [if_pos hjn] at hterm
      have hd : 2 ≤ j + 1 := by
        by_contra h
        have hz : j = 0 := by omega
        subst j
        rw [← hterm] at hpos
        simp [simplexWeight] at hpos
      have hn1 : n - (j + 1) ≠ 1 := by
        intro he
        rw [he, cappedValue_one, mul_zero] at hterm
        exact hpos.ne' hterm.symm
      obtain ⟨parts, hsum, hall, hval⟩ := ih (n - (j + 1)) (by omega) hn1
      refine ⟨(j + 1) :: parts, ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact hd
        · exact hall x h
      · simpa only [List.map_cons, List.prod_cons, hval] using hterm

def admissibleProducts (n : ℕ) : Set ℚ :=
  {v | ∃ parts : List ℕ, parts.sum = n ∧ (∀ d ∈ parts, 2 ≤ d) ∧
    (parts.map simplexWeight).prod = v}

/-- The capped recurrence computes the maximum over all admissible
simplex products, with no cap on the parts in the set being maximized. -/
theorem cappedValue_greatest (n : ℕ) (hn : n ≠ 1) :
    IsGreatest (admissibleProducts n) (cappedValue n) := by
  refine ⟨cappedValue_attained n hn, ?_⟩
  rintro x ⟨parts, rfl, hparts, rfl⟩
  exact admissible_product_le parts hparts

/-- The multiplicative period applies to the unrestricted product maxima. -/
theorem unrestricted_product_periodicity (n : ℕ) (hn : 100 ≤ n) :
    IsGreatest (admissibleProducts (n + 13)) (simplexWeight 13 * cappedValue n) := by
  rw [← cappedValue_periodicity n hn]
  exact cappedValue_greatest _ (by omega)

end Towell088Max


/- The general bound below excludes large factors in *every* maximizing list.
The preceding lemmas and table come from Alexander Richard Towell's MIT proof
65f2ba91-5e18-4ff6-b01c-4d8afdc10578. The written argument is in the growth
and optimizer supplements. OpenAI Codex assisted with the proofs. -/
namespace Towell088Max

lemma admissible_prod_pos (xs : List ℕ) (h : ∀ d ∈ xs, 2 ≤ d) :
    0 < (xs.map simplexWeight).prod := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (simplexWeight_pos _ (h _ (by simp)))
      (ih (fun e he => h _ (List.mem_cons_of_mem _ he)))

lemma large_parts_improvable (xs : List ℕ) (h : ∀ d ∈ xs, 2 ≤ d)
    (bad : ∃ d ∈ xs, 20 ≤ d) :
    ∃ ys : List ℕ, ys.sum = xs.sum ∧ (∀ d ∈ ys, 2 ≤ d) ∧
      (xs.map simplexWeight).prod < (ys.map simplexWeight).prod := by
  induction xs with
  | nil => simp at bad
  | cons d xs ih =>
    have hd := h d (by simp)
    have ht : ∀ a ∈ xs, 2 ≤ a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    by_cases hlarge : 20 ≤ d
    · refine ⟨d / 2 :: (d - d / 2) :: xs, ?_, ?_, ?_⟩
      · simp only [List.sum_cons]; omega
      · simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, ht⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (simplexWeight_split _ hlarge) (admissible_prod_pos _ ht)
    · obtain ⟨e,he,hge⟩ := bad
      have aux : e ∈ xs := (List.mem_cons.mp he).resolve_left (by omega)
      obtain ⟨ys,hs,hy,hlt⟩ := ih ht ⟨e,aux,hge⟩
      refine ⟨d :: ys, by simp [hs], ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨hd,hy⟩
      · simp only [List.map_cons, List.prod_cons]
        exact mul_lt_mul_of_pos_left hlt (simplexWeight_pos _ hd)

set_option maxRecDepth 100000 in
theorem nineteen_optimal :
    IsGreatest (admissibleProducts [19].sum) (([19].map simplexWeight).prod) := by
  have h : ([19].map simplexWeight).prod = cappedValue 19 := by
    rw [cappedValue_agrees 19 (by omega)]
    decide +kernel
  rw [h]
  exact cappedValue_greatest 19 (by omega)

end Towell088Max

theorem solution :
    let w : ℕ → ℚ := fun d =>
      if 2 ≤ d then ((d + 1) * d ^ d : ℕ) / (Nat.factorial d : ℚ) else 0
    let optimal := fun parts : List ℕ =>
      (∀ d ∈ parts, 2 ≤ d) ∧ IsGreatest
        {v : ℚ | ∃ xs : List ℕ, xs.sum = parts.sum ∧
          (∀ d ∈ xs, 2 ≤ d) ∧ (xs.map w).prod = v}
        ((parts.map w).prod)
    (∀ d : ℕ, 20 ≤ d → w d < w (d / 2) * w (d - d / 2)) ∧
    optimal [19] ∧
    (∀ D : ℕ, (∀ parts : List ℕ, optimal parts → ∀ d ∈ parts, d ≤ D) ↔ 19 ≤ D) := by
  let optimal := fun parts : List ℕ =>
    (∀ d ∈ parts, 2 ≤ d) ∧ IsGreatest (Towell088Max.admissibleProducts parts.sum)
      ((parts.map Towell088Max.simplexWeight).prod)
  have h19 : optimal [19] := ⟨by simp, Towell088Max.nineteen_optimal⟩
  refine ⟨Towell088Max.simplexWeight_split, h19, ?_⟩
  intro D
  constructor
  · intro h
    exact h [19] h19 19 (by simp)
  · intro hD parts ho d hd
    by_contra h
    obtain ⟨ys,hs,hy,hlt⟩ :=
      Towell088Max.large_parts_improvable parts ho.1 ⟨d,hd,by omega⟩
    exact (not_lt_of_ge (ho.2.2 ⟨ys,hs,hy,rfl⟩)) hlt
