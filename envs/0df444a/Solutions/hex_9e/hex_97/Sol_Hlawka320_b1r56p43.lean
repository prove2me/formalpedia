-- Prove2me | solution 1 for Hlawka320.b1r56p43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:21:25.397487+00:00
-- url     : https://prove2.me/submissions/52c165d6-e4de-4dfe-961b-5274753d633f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative105d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225510581177, 10225510581180), (10452547179315, 10452547179318), (10681096764152, 10681096764155),
  (10911146610172, 10911146610175), (11142684285086, 11142684285089), (11375697638903, 11375697638906), (11610174793574, 11610174793577),
  (11846104133139, 11846104133142), (12083474294382, 12083474294385), (12322274157926, 12322274157929), (12562492839772, 12562492839775),
  (12804119683231, 12804119683234), (13047144251240, 13047144251243), (13291556319035, 13291556319038), (13537345867158, 13537345867161),
  (13784503074780, 13784503074783), (14033018313319, 14033018313322), (14282882140352, 14282882140355), (14534085293774, 14534085293777),
  (14786618686222, 14786618686225), (15040473399731, 15040473399734), (15295640680615, 15295640680618), (15552111934560, 15552111934563),
  (15809878721921, 15809878721924), (16068932753206, 16068932753209), (16329265884744, 16329265884747), (16590870114523, 16590870114526),
  (16853737578194, 16853737578197), (17117860545228, 17117860545231), (17383231415220, 17383231415223), (17649842714336, 17649842714339),
  (17917687091890, 17917687091893), (18186757317050, 18186757317053), (18457046275668, 18457046275671), (18728546967221, 18728546967224),
  (19001252501863, 19001252501866), (19275156097588, 19275156097591), (19550251077482, 19550251077485), (19826530867085, 19826530867088),
  (20103988991830, 20103988991833), (20382619074585, 20382619074588), (20662414833262, 20662414833265), (20943370078525, 20943370078528),
  (21225478711556, 21225478711559), (21508734721908, 21508734721911), (21793132185425, 21793132185428), (22078665262223, 22078665262226),
  (22365328194748, 22365328194751), (22653115305883, 22653115305886), (22942020997127, 22942020997130), (23232039746817, 23232039746820),
  (23523166108422, 23523166108425), (23815394708874, 23815394708877), (24108720246959, 24108720246962), (24403137491754, 24403137491757),
  (24698641281112, 24698641281115), (24995226520189, 24995226520192), (25292888180018, 25292888180021), (25591621296121, 25591621296124),
  (25891420967167, 25891420967170), (26192282353663, 26192282353666), (26494200676685, 26494200676688), (26797171216643, 26797171216646),
  (27101189312085, 27101189312088)
]

def supportGridRelative105d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative105d32n64[i.val]!⟩

theorem supportGridValidRelative105d32n64 : supportGridRelative105d32n64.Valid (105/73:ℚ) (105/73:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560430_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_0_valid : cap_relativeHlawka320Band1BoxCap560430_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_1_valid : cap_relativeHlawka320Band1BoxCap560430_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_2_valid : cap_relativeHlawka320Band1BoxCap560430_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_2) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_3_valid : cap_relativeHlawka320Band1BoxCap560430_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_4_valid : cap_relativeHlawka320Band1BoxCap560430_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_5_valid : cap_relativeHlawka320Band1BoxCap560430_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_6_valid : cap_relativeHlawka320Band1BoxCap560430_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_6) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560430_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560430_7_valid : cap_relativeHlawka320Band1BoxCap560430_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560430_7) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560430 : ChartReplay 64 167 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 1488806238315074717243931847436208267369980250729937164982767214639509234105254139669139929135360508613814819408978337443398754114039681627567705022916278678794865969615466072126363377304024992357735185066026678200874074737978980268905036016159741327441959020314618877080761245992662298952986603331461212080291782579735022116470801987529915985759544846558863894290120880055196830224998198642340893358881079137530454353186049697705254408393189015373672951215759488519075213254639516911839137307345268645280479418799859801524948013257047578987175187032515931720949044740827934594556112725065456193762321852485624394389525800575578591415655561948118949411792716450098011134489342713201478609070707673869355812894998919781723050789490534423107781507486115161709812247135926066009284310235274152078707812172718791617036706684255670744053939987293511843721764625942191786733090401632784486899407924907849636165933364376309995021823527552880433608771451758268955302495528533429584409144974948442979347017696360047279428241374468049293978407601117009788339162354529617901466335782567673650962583480108302848730900531289446775835556895009781381564715138794963858917972404443638363100518944741925489484021907501576370069903746291236268335338706245737860389776097194023111262228234873230357097665003851169487614789307115866463688948499771631602507686360098299551342067420083745367672819115240556726121895769308983680879248058296707112055876250308998822685843255041706203847989330591414587411497652946266312281249694301991363670603183304204020011441882993949786631760632192802798819129911183665074089420362078671782024349058106979018248135263689373423790839961739012244979368499348960006849022306492198137496293537413303249792075927365201457101951363742933367200216536133300890452365358584139132619623094096268012440539268524142193746330616405982357803062004793398237389366895960012106629213870173405334520072658164004343750584102752790142473255513371141707757730977117205480429865517496895166024915085220518937406842460735802016079741355560341613292800408837042179272412453014224275147710038920261147327538136064670575739447392599729540259778810834102164545097726490055808239207928958727404914842933519733523330193759665467536943025889527598066497706120362654674145990243389868258880161265181563506526649855427262015959580245801769333048876433520219183550196742566612862093019000818266502395935068776408234818294230081406368943982963072603771364086565693437142962519503375479682106183441055156462663081949935649934431316376528855759272577676537790142862554488862651318211057862039926895686588879396741504314532529719559974470046048688483803790852333976393425796652903661755022365574666870296365032912752623308693590553901766492492508083918827226601372587537468589028520614446729025391084218624788990737501616267882008352036828666201225549090921951106129696827398138429562037020251157669370445869533428923249662997914843236743997605876043647466910585501801204526392589337179288843343096959059730951498598694554255013751681912980273824741175347106171120518455551642182342114669032227880655075981401868051245221408178840130265496418009544251670116566673837521459446925313748513329039683312229375383794401535210969056241478315816653845470748152894012031762618668553230158479299093652996632665469143543190130645238541535950422368721252086718826104796837138728329886685391441193774599543475494866944241472722856175166789186905419739913607312089485511000387691567028214692962248404396455511490741174664494668520172511913898270757214708894930172420898814109802168036040465642210011460854256742761550035682872200160551662536882395830296680679459857913990949567376171726715076140197651875724004040666059861965448462381064081557193816129749623528990953287974741560295041288440461460891114939067848349121512927303806727838225973924119693500890977116521725290236008563433565980479450391512246138187783437509865383128669823688540003848354587416055642674183622852185054127478428108449275810171512947992917333242496492937942618179160148664454472801142072280237768152722826842510275131107507427726529952849645277813886284720477313620444346129526329037942263368078791155777484832815915505703425174185778437528367273656384171549684539088046521432847571334973222299041068248796611688731876258514921926708943679113153682480418789380644103055285466086401096 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560430_0,cap_relativeHlawka320Band1BoxCap560430_1,cap_relativeHlawka320Band1BoxCap560430_2,cap_relativeHlawka320Band1BoxCap560430_3,cap_relativeHlawka320Band1BoxCap560430_4,cap_relativeHlawka320Band1BoxCap560430_5,cap_relativeHlawka320Band1BoxCap560430_6,cap_relativeHlawka320Band1BoxCap560430_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560430_0 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592684111360069776701361116999408238410596146794942200410070472209370634752363735755053931366153763661955662779055091011866980259276160638052117970828693412383674210614117859660669285186075911958776392932236077343120606385689769023245026383507585 (-3523452283981630775979561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_1 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592081489555697930293689074799105190974386239040950506174953034029312636400309634561407792760458561628328052001512342030921333741073774425604065627576309071209953586167114314560669460214724643386015299857064771708583298017426394495211514604798081 (-3522861306622819705523973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_2 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592682340168735768727640633710487044711341845921664354120163868790368662814967650733712442660612495453290062919135641693492838019053110950263872904216414002205127070568928857794866130072770312710330274642295563406647750292168490348640001327865985 (-88086264760493676889179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_3 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592076853201912511341610532943833878233704024669586094521164394436109164487180955112858323109076323926959834123580653821609153216353898777697961272613279728711151030110077711595645814505922578261138265142707380459557562348658882699694966658084993 (-880714182114881614365393/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_4 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3594032170293560223238324416673205753967165166358989860706387845031783603289239863692569435879542697894274692927123533736291061131353739342192186122432993280099572832356996625697705732075586290124119203992106588397073329712512868221142455337300097 (-1762387159797057159015393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_5 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592267959537436004408411723248165674448853689252278476541009203832420474413006541981714091443498996331746924807363616002010780951907513663352571995943021540896329157223313682035567927914117959512376199033824722048210194294725289994749727313698945 (-3523044162578419673154759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_6 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3591998451938463608440099016976046574481117119686298603141665331100722652875222726348218142208697714924143648335215820541005185932762345232443945207539852072882782361008546433627892265995771540113608665947988396628895626238472814982779608268038273 (-1761389899193298158896179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_7 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3578589231195530212429648237295288427697873810833267587734417293533007859670297850007661767885167939198217239214057483152108627397297250047856233734866396992930158464706468323175983091400613685928651007770301171263204228234174040426880906577932417 (-1754814492961999025468187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_8 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3593387691070464059633341678361104803507604949682312355185907867660924180870877675648054008129769816830479220277634179548344703353689749273049715237070992787604090148983793338247748620872613448967450190029723457782229815799597521001500465313837314 (-35241422938560637053/8515000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_9 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592736413598277528632133360182419606937781085575863370186642073818319805264783153769907480003422321529807641274034983096253599361704040888819428661605609284178041832052399984245981891284591065734638718105078127609587764570683822165255452789272834 (-3523503588328236753954759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_10 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3593763626431048550548342022489541887453520671832252083038394518518487544776973515798944220382635283511769864447705323465426021068556990337355605339468799763187818973785416470935463933128264599736524054810180792155002142468354172060553995075940610 (-3524510948509327915295241/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_11 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3593171762009336576522730446433650863164686756176422900022693501649547491131669549148230938061957279430929772130986569902106451050206012535502699800041044506445285223619482162746717908623899287199728135694848754585462140753055382144747252342288642 (-1761965245812836503771179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_12 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592709090367261127621547777838902877010193822434951894762127130002149997294171711826372212752634078324840273334309911287931866542432360829200630831237604932064739815991762850189200923569155465667644543826461709206449503259527010808106801642188930 (-88086919392429610237929/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_13 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592421688526431476177592654220185295937265794149936282593072875347033441156276918566086226204617134441796275985576200381773977569673299206871896714324733681063699600281216522019173282868597416776471536205896462886261410066460388200298085095063682 (-3523194874658721762954759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_14 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592895117551166076048779898125304089198667249343157171505649526333039707374605188511110499473360326962236607210952065913951807024640872476155350114621160368752930871469934839710809388133192775796348829629816274840600080030865525235154917400785026 (-3523659174671481129504759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_15 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592737455475532519975430689861615768464581962254352973965493291477297402950898337759639933734063775927923791585014369239571082911104675756116583682074983371138386793484510788564483945690858478697868542623350935894685412536041680192264328471507074 (-1761752298387015879796179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_16 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3590553550514107742778496057141758206194861932110768187086627652372008133800018227169567964335563532704026611946451019248395694177329566747359797269063311876080892993011698622517155053010179462092907273277165614843148483252501850837868146311524615 (-3521362745654543247789129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_17 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3593533605980046341200745090138643116871519358877179067378749948627117976359805067093851586343388674216613628708450380152569006747046520289043490492962337708873047388850101199975503470089562515401178074138358505655742560368430738930529680295706753 (-1762142694489808772468187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_18 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3578742673668281087929999855202290660967193712204852779798428636478854973586934723441485645701330607543249890381353986603529857237721475022396461656984901870484894294803621270158094726617557250987580699099485273206865204564961496836632709702754433 (-3509779499774121402939129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_19 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3593157540384804004742526263393482629342593045234691617403645101737675598923871658004389852389706692780257447790191304724866549599704805099449529285669884458492240150824294153917825328980226802735518793169122624623562319645088853170138008215318786 (-704783338780529142523983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_20 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3592822602894208709381190408250889318847737838443016171401750547867188354539396001807513656101382347713810016522719443859987336202700672381102166360019313170145127148376233929876571799255544006999579883681276364851616667377262460475136170024202502 (-704717611298267842573983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560430_21 : ReplayLeaf 167 8 := (decodeReplayLeaf 16 3591734648617462996574313558507321082302084792216049051246218705073506758675305081710580220770012536687224409139124993162083982775445128884599593994422432707043876681207693341322481045435686464244944580571880273895860376162821628805846770452754695 (-880630285412891986110471/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560430 : ChartTree 167 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560430_4)
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_6))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560430_7))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_11)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_13))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560430_15))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560430_16)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560430_17)
        (.leaf leaf_relativeHlawka320Band1BoxCap560430_18))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560430_19)
          (.leaf leaf_relativeHlawka320Band1BoxCap560430_20))
        (.leaf leaf_relativeHlawka320Band1BoxCap560430_21)))

private def supportIndex_relativeHlawka320Band1BoxCap560430 {n : ℕ} (start : ℕ) (h : start+n≤167)
    (j : Fin n) : Fin 167 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560430_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560430.support (supportIndex_relativeHlawka320Band1BoxCap560430 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560430_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560430.support (supportIndex_relativeHlawka320Band1BoxCap560430 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560430_through167 : ∀ j : Fin 39, ((model_relativeHlawka320Band1BoxCap560430.support (supportIndex_relativeHlawka320Band1BoxCap560430 128 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560430 : ∀ j, ((model_relativeHlawka320Band1BoxCap560430.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560430 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560430_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560430 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560430_through128 a
    rwa [hEq] at hValid
  by_cases ht167 : j.val<167
  · let a : Fin 39 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560430 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560430_through167 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560430_0_valid : leaf_relativeHlawka320Band1BoxCap560430_0.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560430_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_1_valid : leaf_relativeHlawka320Band1BoxCap560430_1.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560430_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_2_valid : leaf_relativeHlawka320Band1BoxCap560430_2.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560430_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_3_valid : leaf_relativeHlawka320Band1BoxCap560430_3.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560430_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_4_valid : leaf_relativeHlawka320Band1BoxCap560430_4.Valid model_relativeHlawka320Band1BoxCap560430 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560430_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_5_valid : leaf_relativeHlawka320Band1BoxCap560430_5.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560430_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_6_valid : leaf_relativeHlawka320Band1BoxCap560430_6.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560430_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_7_valid : leaf_relativeHlawka320Band1BoxCap560430_7.Valid model_relativeHlawka320Band1BoxCap560430 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560430_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_8_valid : leaf_relativeHlawka320Band1BoxCap560430_8.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560430_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_9_valid : leaf_relativeHlawka320Band1BoxCap560430_9.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560430_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_10_valid : leaf_relativeHlawka320Band1BoxCap560430_10.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560430_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_11_valid : leaf_relativeHlawka320Band1BoxCap560430_11.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560430_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_12_valid : leaf_relativeHlawka320Band1BoxCap560430_12.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560430_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_13_valid : leaf_relativeHlawka320Band1BoxCap560430_13.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560430_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_14_valid : leaf_relativeHlawka320Band1BoxCap560430_14.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560430_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_15_valid : leaf_relativeHlawka320Band1BoxCap560430_15.Valid model_relativeHlawka320Band1BoxCap560430 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560430_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_16_valid : leaf_relativeHlawka320Band1BoxCap560430_16.Valid model_relativeHlawka320Band1BoxCap560430 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560430_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_17_valid : leaf_relativeHlawka320Band1BoxCap560430_17.Valid model_relativeHlawka320Band1BoxCap560430 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560430_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_18_valid : leaf_relativeHlawka320Band1BoxCap560430_18.Valid model_relativeHlawka320Band1BoxCap560430 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560430_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_19_valid : leaf_relativeHlawka320Band1BoxCap560430_19.Valid model_relativeHlawka320Band1BoxCap560430 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560430_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_20_valid : leaf_relativeHlawka320Band1BoxCap560430_20.Valid model_relativeHlawka320Band1BoxCap560430 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560430_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560430_21_valid : leaf_relativeHlawka320Band1BoxCap560430_21.Valid model_relativeHlawka320Band1BoxCap560430 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560430_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560430 : tree_relativeHlawka320Band1BoxCap560430.Valid model_relativeHlawka320Band1BoxCap560430 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560430_0_valid,leaf_relativeHlawka320Band1BoxCap560430_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560430_2_valid,leaf_relativeHlawka320Band1BoxCap560430_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560430_4_valid,⟨leaf_relativeHlawka320Band1BoxCap560430_5_valid,leaf_relativeHlawka320Band1BoxCap560430_6_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560430_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560430_8_valid,leaf_relativeHlawka320Band1BoxCap560430_9_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560430_10_valid,leaf_relativeHlawka320Band1BoxCap560430_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560430_12_valid,leaf_relativeHlawka320Band1BoxCap560430_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560430_14_valid,leaf_relativeHlawka320Band1BoxCap560430_15_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560430_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560430_17_valid,leaf_relativeHlawka320Band1BoxCap560430_18_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560430_19_valid,leaf_relativeHlawka320Band1BoxCap560430_20_valid⟩,leaf_relativeHlawka320Band1BoxCap560430_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560430 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560430.orders model_relativeHlawka320Band1BoxCap560430.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560430,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560430.orders model_relativeHlawka320Band1BoxCap560430.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560430.orders model_relativeHlawka320Band1BoxCap560430.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560430.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560430_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560430.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560430.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560430,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560430.signs i (model_relativeHlawka320Band1BoxCap560430.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560430 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560430,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560430 valid_relativeHlawka320Band1BoxCap560430
private def cap_relativeHlawka320Band1BoxCap560431_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560431_5_valid : cap_relativeHlawka320Band1BoxCap560431_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560431_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560431 : ChartReplay 64 73 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 187875857504231137665192121642923217225759052951278226803335730598706463469469040654119249268075706799271167658765458297312599550141935406328354534614428327681497813522021541806175769773782144489909078181649105072962777192387135229932228248522586129932788944794665168321364645498824756270241477118856161892070647780477161330881928102824028104687801311983662585654705662447630728181079173439803155469267758209028449581037127256428051806529266804373140166385781007693032939677742839753580099611594297101456476323942102417168432192233917598887879950264502743232985655802670624513482262145049771860159720374898438683720149105248680986548504606152674537728140554254389440680772558765605461368089872984912677259198688429231195552187429427316122438025581904683119682039410388252520718261376537201760947493394312520194197923132156978112322677218162106985562314554236295592681581778334386569577336844469007775458037526130885499501881859037508084812086118364665762165346666869104647836290192098054319679748517735599353923747442916593504247739315414085571719955479699981470287223664385081538628793648820544233752128081003822364221020138245442003884681121569183647231015665798039828254013426652946464952017148741168608412822792335664931038765996479155878086757699394868508552886562273110395981352140697655681582533998252851985201363067400853415076461461666689850581702960377672373933748103164282842032489528445467083638039760081251453288302469420490589367847237238092354665029109001120233091576759320433075188970570344758726049901479114900548393646068016519376502406807128283619241220057329666755574326186764709598912239243089544860653962999007462539465165619139161343322888293503484561889374858532241371393359139166063646017022920970643631426805664268759675825469954804911345434487326964053349134180658029892898101308217113366993652443474523764562043603098363017512254966441344476241788466080578701588 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560430_4,cap_relativeHlawka320Band1BoxCap560430_0,cap_relativeHlawka320Band1BoxCap560430_3,cap_relativeHlawka320Band1BoxCap560430_2,cap_relativeHlawka320Band1BoxCap560430_5,cap_relativeHlawka320Band1BoxCap560431_5,cap_relativeHlawka320Band1BoxCap560430_1,cap_relativeHlawka320Band1BoxCap560430_6,cap_relativeHlawka320Band1BoxCap560430_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560431_0 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3592737403381670280924538055170076976846439591070870759155652621664675383765021268593288906028904075893752993134392650648136684424866730345972882958163299570990844136136892682373345515472726522827674922148037244336169933707608696263327881894785280 (-1761752238842584057318187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_1 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3589750627807435997986329954371678556082740580700197242319812724159416052194100727217159154122627172726879888749263190332155445348512964585203818076576750933262206227347365570324858583462440727745839730643001566225526014768380951833660878811263232 (-1760287682412660725443187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_2 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3582902603031799648433299517170084031738983508898546898210068296037841655131308034916416313942271910819678532760080671321642541002156702924057245602618987179809613111020623575344803966378417325145988169088932637961646001559593180822809468328013954 (-878464806475542605370579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_3 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3592502251685185211156516486134801785617009663519950897663687379653082628038627053527795138667082749747486959143582913445260810611886246806168846633146205660082935512087809590443031600780153404019877321491516142391543923108981876997522674842038533 (-880818483846289668120579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_4 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3594018912405489055569788699573539428188297152694383172833050583537242952738018387027704089710051451106628149715442241437548937282586066527476774697115952633913705190270989798420490541648906848309495245928724992380667963388398282952779024315412738 (-88119035038900721265429/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_5 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3592657960240965420023573512957509214676741414260644454728766124243824784992113338727174171471274243949421734268237780005562022724068565600135555536208985448128430435049101640471574373622821348461866425326936540111859838900081839771935400851632386 (-3523426604608685274954759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_6 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3594034983362149581382845761267254697972903153084744782505670420448256184648245438102297348197470110465521339448492689753543475517854002457585047742915062294880959935795979617181112588076770969386329264326244325198576921932264956934962179310579970 (-1762388574924679287718187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_7 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3593915584228710520795852870953718797283957854152721948370263863460355616855247846658680633232373639738650645894775596677194625212571008999318017369018347805792702170618839282941788217312816019874491459299118091886134600070854046581719738580607104 (-3524660056058675613235071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_8 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3593493493705723385511735569485025466647186351661630364893753395119931853600308286013587780241115837485891830222645158686597472856428957360938268226472383004463166380342031555707706217345580951911748106805657742903786087863047432500897709231403265 (-1762123009546740621040393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_9 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3590240440352007065535029662478922477567073022986749237589618114183650323041126682109167897934130674312523815574243273102760474867020674301631225139421017148073709072255107347683753032736348837539322358533572507617927769915703149008195511859740802 (-440131965637752156622091/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_10 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3593698170492494615011276781571246953558290357124541128689142542153876057934959059406492952784788373275817134367873667827585351311369704111451755298966965325215045320443310313513859448699695304102338228418036582235186106434381108567676028166304002 (-440555851518521624865841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560431_11 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 3593722810889578828515339388095914201300252370237298911517063883019373357121760394399480472803894114414700425035801504293134634223008615285526810995944252803331367791441403188532175923145176112270757046346155926842692840001237314769345027851206784 (-1762235494973828402872971/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560431 : ChartTree 73 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560431_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560431_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560431_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560431_3))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560431_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560431_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560431_6))
        (.leaf leaf_relativeHlawka320Band1BoxCap560431_7))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560431_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560431_9))
          (.leaf leaf_relativeHlawka320Band1BoxCap560431_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560431_11)))

private def supportIndex_relativeHlawka320Band1BoxCap560431 {n : ℕ} (start : ℕ) (h : start+n≤73)
    (j : Fin n) : Fin 73 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560431_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560431.support (supportIndex_relativeHlawka320Band1BoxCap560431 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560431_through73 : ∀ j : Fin 9, ((model_relativeHlawka320Band1BoxCap560431.support (supportIndex_relativeHlawka320Band1BoxCap560431 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560431 : ∀ j, ((model_relativeHlawka320Band1BoxCap560431.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560431 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560431_through64 a
    rwa [hEq] at hValid
  by_cases ht73 : j.val<73
  · let a : Fin 9 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560431 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560431_through73 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560431_0_valid : leaf_relativeHlawka320Band1BoxCap560431_0.Valid model_relativeHlawka320Band1BoxCap560431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560431_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_1_valid : leaf_relativeHlawka320Band1BoxCap560431_1.Valid model_relativeHlawka320Band1BoxCap560431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560431_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_2_valid : leaf_relativeHlawka320Band1BoxCap560431_2.Valid model_relativeHlawka320Band1BoxCap560431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560431_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_3_valid : leaf_relativeHlawka320Band1BoxCap560431_3.Valid model_relativeHlawka320Band1BoxCap560431 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560431_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_4_valid : leaf_relativeHlawka320Band1BoxCap560431_4.Valid model_relativeHlawka320Band1BoxCap560431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560431_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_5_valid : leaf_relativeHlawka320Band1BoxCap560431_5.Valid model_relativeHlawka320Band1BoxCap560431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560431_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_6_valid : leaf_relativeHlawka320Band1BoxCap560431_6.Valid model_relativeHlawka320Band1BoxCap560431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560431_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_7_valid : leaf_relativeHlawka320Band1BoxCap560431_7.Valid model_relativeHlawka320Band1BoxCap560431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560431_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_8_valid : leaf_relativeHlawka320Band1BoxCap560431_8.Valid model_relativeHlawka320Band1BoxCap560431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560431_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_9_valid : leaf_relativeHlawka320Band1BoxCap560431_9.Valid model_relativeHlawka320Band1BoxCap560431 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560431_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_10_valid : leaf_relativeHlawka320Band1BoxCap560431_10.Valid model_relativeHlawka320Band1BoxCap560431 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560431_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560431_11_valid : leaf_relativeHlawka320Band1BoxCap560431_11.Valid model_relativeHlawka320Band1BoxCap560431 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560431_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560431 : tree_relativeHlawka320Band1BoxCap560431.Valid model_relativeHlawka320Band1BoxCap560431 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560431_0_valid,leaf_relativeHlawka320Band1BoxCap560431_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_3_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560431_4_valid,leaf_relativeHlawka320Band1BoxCap560431_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_7_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560431_8_valid,leaf_relativeHlawka320Band1BoxCap560431_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560431_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560431 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560431.orders model_relativeHlawka320Band1BoxCap560431.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560431,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560431.orders model_relativeHlawka320Band1BoxCap560431.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560431.orders model_relativeHlawka320Band1BoxCap560431.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560431.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560430_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560431_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560431.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560431.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560431,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560431.signs i (model_relativeHlawka320Band1BoxCap560431.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560431 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560431,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560431 valid_relativeHlawka320Band1BoxCap560431
private def cap_relativeHlawka320Band1BoxCap560432_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4992364137839/5000000000000:ℚ),(1490949/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560432_7_valid : cap_relativeHlawka320Band1BoxCap560432_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560432_7) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560432_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9953333950243/10000000000000:ℚ),(3165313/100000000:ℚ),(67109/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560432_8_valid : cap_relativeHlawka320Band1BoxCap560432_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560432_8) (p:=(131/40:ℚ)) (caps:=![⟨(41598643229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560432 : ChartReplay 64 125 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 67157381528130959120844722178251161639648686543781780122708650755019415399690251281695468241107464174870552079937400438045655635035835788538166142947209617809308565684361742112004571441003750173666101284490288763194704728433110268676259271985382678212122640716319059290947680453433877809518641947321177174945515245931124205042131072414584078093186627756743262876630180844156582431054543485441367473647766764121565195932399743576048691388994742509739835070561888237520010110913736009999685314257930641300961107842167864257492877871606312724062463942495218515044013112109467257350446513858090305002463773584594577711478022429870521240393245842734386875478604741938360240873311741494784314118647826469776256986780471584748138662584135125525305525168113332565293598067723874462465097688613969802676252428998792151892602788213519866017759188782693024067290368043186391159778257747333189305548180625767469519860415844513262461547938342800675316842583383146784064127715004886859851961073364932697282308867636246299268901190573540876331838767959422378082325235904127610754772942720829391104797213609090882912810332532285963430024812338524085914454228807488859065976530345532121201455527458354302663277066425774070809759216395973083069760462836180130766594620045525959284413320953707383145967093886572736681778183415631735323855959678293694911085911008664753997699996710330496775783981012798535397654208919085940006122974203374557693767272244458775034920079393793298892849964479409265321116653157213527451400098115180934814299855601304552831926197768144927563626826473295423406783418761988670149595485108894731594821136093692650317183848156092315461818599240707735613240599463740501992232046412789086496257413959327083407236353571497101637611635435318067879195726431907258291825766115563142999113482822771658910494917989881511101083911264767257873197122034285034939203401101525976432697113743589324542299975742134703158956030711474652945650832702375919466363775054289856071336492969177425974291365777452659209597735039957451718567741715588987759967388904838206345794943387472073309286556024030506649770020927750597787511581703564867659800862538151008710072212907876659995355892337412192645350670511175420544601106637677709968890453690635245249433701424824977648112234759140074615207733251462660370638489755370680349566408169548675911884216566900183710409688494339879407084068747216958760170625489632436690066353933163706402160092656691147274788796539205849250068210327511485668292882084504776383390114477599504558616453806841402638774206743120597347274150047721710377247690344862753066097308571531536384487423590281294904423056353808639727335301780924895258089175722127053348156232117746233586441913525897367393518238713350707686807989405829305213232439283284786766423566627879113395239675185267784950575229219109110781579393998203954726109129573238125505717143768582476069265131038104155647628937756673016775436591276698190324603587646771865734902478044489649075113386026602138883656658513840488283508835889785711063452989633029033484164189941457563224902715916567685845136803849871572063731395490023902382298618441055665111961253204164422611572898791501102537247541724124522699606892355520125069680656292002288264702231035423188498937276603435 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560430_3,cap_relativeHlawka320Band1BoxCap560430_0,cap_relativeHlawka320Band1BoxCap560430_2,cap_relativeHlawka320Band1BoxCap560430_7,cap_relativeHlawka320Band1BoxCap560430_4,cap_relativeHlawka320Band1BoxCap560431_5,cap_relativeHlawka320Band1BoxCap560430_5,cap_relativeHlawka320Band1BoxCap560432_7,cap_relativeHlawka320Band1BoxCap560432_8,cap_relativeHlawka320Band1BoxCap560430_1,cap_relativeHlawka320Band1BoxCap560430_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560432_0 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593693143434739001190300645072375044244170937258329196726860249544680648056731674579722979184298261221548746121351819883387441304429317553698578430903838431619300882264516520197533153417154902763642319990955904790528825879716191696552476623466752 (-3524441796168058657329561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_1 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593284988020039160641454332271689796975715467088910279686996375564073158157365501438162547058569646206412345770948821359486423470273600759033206338352746671922639128637609366641205805088527408031304459739168171147476808798649469774755171729633536 (-2202525981875433117/532187500000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_2 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3581795868917530204857374580633566254535679573026552398622678563394839104145715456640799743842806310865441817344980331723356700487666283699429453725666159959634231922476643517207969251711803036807235675398544210307148020209899420738121027186557056 (-878193455082052711283079/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_3 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3592973362533027504557953482696463692014680173287093578515438683363407115143371814394570134535077687839985889995567829027842104752448161577723889432730623005188139507579549499163448703551792562229617257587368218186411505343481169098239781515260165 (-1761867984274217911093187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_4 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593990443109492366933450194871868181300261037748811437728581250039661726361833891177360217492078855102452775112852505633949089904538573611175494463405324038052356590368665542036768190399490823944629714694371850235664246268810726783282406576845057 (-11014792099878786482163/2660937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_5 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3591813023833980773372015603221324540046723424887586354814966563269717146864186964422400536163681920785299767700629055555996003302994260277234764864075154892268785477346874459668006096494542003943962580593652230340623200276494121569829817519141121 (-3522597983254177123893187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_6 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3588344432123108432657368925196900168750165009826770950742089867984139858717725177253513558321405556193914205514589516449835381324707457787263589679338302469544672665865189967476736699531262035755069372904885502388370279665175231691540496960004226 (-3519196235463326523773973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_7 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3594029070708726693724223496703804972187749393806873179483951946607668837997682008188557009375114621340087026443476790555858501152992146936159449284987001223646638902511355855885756762001751898939844701597859307785858765847392650183355246691709185 (-3524771342295004211604759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_8 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3592932520944625612620296978992937672392990569103790782249505431590873037108665903571948854332849019844381517955642117874469257420865490132184913943342805320485690048636346120412189466425488330129839002976855201132443750384360645388516925048058113 (-880923976492426277784407/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_9 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3592503163327783475177807627008935369143141311974466472037302435477701491681700171176439930326552245879934032269289109301946867596326179656734092756741778660236484857269158676746086721224728002632810080856947609883630881779971106615323334105854209 (-1761637421350643401509207/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_10 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3589572597031464568615802443564265326152654401329592935189708104519913338911911882366261464360889568040390048227339821724316647886266610455735192251778390126190968628257826592736280707444833559537729754974657362523822307932324085634725065220534402 (-1760200382254145417040393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_11 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593236150023704163899043045032670735447119577403470119130221315256070229262044224550306131829200390225164381600215647792739795276564884618464755024950122730178405969410506804946701973097565528749984088540690322436541235408398499555182794003673344 (-3523993699285838698223973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_12 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593445775727437963215706387926816553178514716126463253004729027141687625564874785915962557648602796431762613177529831226550901391148643723249676954184433890297311302993448594807734784937794640220642319827281729783967835295466683218101289616109824 (-3524199293888677902354759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_13 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593279466070586394044733708348352216873404845867784343501182655415109799147216274160248591151027884695339796725323833972564152874459934174320811350101183903497925668906298850742803614955242964987993989770671267966933084498309596568867570972131456 (-704807220423540408433983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_14 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3591584956902831156577276849704576811887690167974168081323813699191220517937735646472130961273623269083938106018960943337598084437181282485606336417418366966110999755740357785178475025281738174188129415140755779339174814481388746918162386349760640 (-3522374250900677403223973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_15 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3592735059157845603930794381036639928801001653265839023245595039809275581351113374492957696400684094696856458926278361656893013138973954222964160107657638685076468075157459684498653342319362851227621547201470025235282607470558113259352120544162052 (-3523502230004772911173973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_16 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593263186738475199997716799497339334083071142119888398285979048308691931990424215047611098543352170744132835971503823686734324829597749003513615731622978848768919628723155711246803455579412585996669452154179916989406332249049759876826346411487492 (-3524020329179328779904759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_17 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593757375167517736961843382998263408327911810745879977796881245188659021964165049853730280829082002574231497133940102968793992387489682219878227745713962800123841663575411555442490751660117788819752381760382510809967255281116927321630699994968324 (-704900963174822048023983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560432_18 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3593882139968821205848609468356381637659724266109734558990130723452451713490690111892961584139075775482833808947231671401312244573653796230988500035435794807190490067131995969038690140429759807330773272813676410039039339402031108899849797955997826 (-1762313598885087266993913/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560432 : ChartTree 125 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560432_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560432_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560432_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560432_3))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560432_4)
                (.leaf leaf_relativeHlawka320Band1BoxCap560432_5))
              (.leaf leaf_relativeHlawka320Band1BoxCap560432_6))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560432_7)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560432_8))
                (.leaf leaf_relativeHlawka320Band1BoxCap560432_9))
              (.leaf leaf_relativeHlawka320Band1BoxCap560432_10)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560432_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560432_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560432_13)
          (.leaf leaf_relativeHlawka320Band1BoxCap560432_14)))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560432_15)
            (.leaf leaf_relativeHlawka320Band1BoxCap560432_16))
          (.leaf leaf_relativeHlawka320Band1BoxCap560432_17))
        (.leaf leaf_relativeHlawka320Band1BoxCap560432_18)))

private def supportIndex_relativeHlawka320Band1BoxCap560432 {n : ℕ} (start : ℕ) (h : start+n≤125)
    (j : Fin n) : Fin 125 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560432_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560432.support (supportIndex_relativeHlawka320Band1BoxCap560432 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560432_through125 : ∀ j : Fin 61, ((model_relativeHlawka320Band1BoxCap560432.support (supportIndex_relativeHlawka320Band1BoxCap560432 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560432 : ∀ j, ((model_relativeHlawka320Band1BoxCap560432.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560432 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560432_through64 a
    rwa [hEq] at hValid
  by_cases ht125 : j.val<125
  · let a : Fin 61 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560432 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560432_through125 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560432_0_valid : leaf_relativeHlawka320Band1BoxCap560432_0.Valid model_relativeHlawka320Band1BoxCap560432 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560432_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_1_valid : leaf_relativeHlawka320Band1BoxCap560432_1.Valid model_relativeHlawka320Band1BoxCap560432 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560432_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_2_valid : leaf_relativeHlawka320Band1BoxCap560432_2.Valid model_relativeHlawka320Band1BoxCap560432 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560432_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_3_valid : leaf_relativeHlawka320Band1BoxCap560432_3.Valid model_relativeHlawka320Band1BoxCap560432 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560432_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_4_valid : leaf_relativeHlawka320Band1BoxCap560432_4.Valid model_relativeHlawka320Band1BoxCap560432 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560432_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_5_valid : leaf_relativeHlawka320Band1BoxCap560432_5.Valid model_relativeHlawka320Band1BoxCap560432 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560432_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_6_valid : leaf_relativeHlawka320Band1BoxCap560432_6.Valid model_relativeHlawka320Band1BoxCap560432 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560432_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_7_valid : leaf_relativeHlawka320Band1BoxCap560432_7.Valid model_relativeHlawka320Band1BoxCap560432 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560432_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_8_valid : leaf_relativeHlawka320Band1BoxCap560432_8.Valid model_relativeHlawka320Band1BoxCap560432 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560432_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_9_valid : leaf_relativeHlawka320Band1BoxCap560432_9.Valid model_relativeHlawka320Band1BoxCap560432 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560432_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_10_valid : leaf_relativeHlawka320Band1BoxCap560432_10.Valid model_relativeHlawka320Band1BoxCap560432 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560432_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_11_valid : leaf_relativeHlawka320Band1BoxCap560432_11.Valid model_relativeHlawka320Band1BoxCap560432 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560432_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_12_valid : leaf_relativeHlawka320Band1BoxCap560432_12.Valid model_relativeHlawka320Band1BoxCap560432 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560432_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_13_valid : leaf_relativeHlawka320Band1BoxCap560432_13.Valid model_relativeHlawka320Band1BoxCap560432 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560432_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_14_valid : leaf_relativeHlawka320Band1BoxCap560432_14.Valid model_relativeHlawka320Band1BoxCap560432 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560432_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_15_valid : leaf_relativeHlawka320Band1BoxCap560432_15.Valid model_relativeHlawka320Band1BoxCap560432 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560432_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_16_valid : leaf_relativeHlawka320Band1BoxCap560432_16.Valid model_relativeHlawka320Band1BoxCap560432 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560432_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_17_valid : leaf_relativeHlawka320Band1BoxCap560432_17.Valid model_relativeHlawka320Band1BoxCap560432 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560432_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560432_18_valid : leaf_relativeHlawka320Band1BoxCap560432_18.Valid model_relativeHlawka320Band1BoxCap560432 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560432) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560432_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560432 : tree_relativeHlawka320Band1BoxCap560432.Valid model_relativeHlawka320Band1BoxCap560432 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560432_0_valid,leaf_relativeHlawka320Band1BoxCap560432_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560432_4_valid,leaf_relativeHlawka320Band1BoxCap560432_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560432_7_valid,leaf_relativeHlawka320Band1BoxCap560432_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_10_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560432_11_valid,leaf_relativeHlawka320Band1BoxCap560432_12_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560432_13_valid,leaf_relativeHlawka320Band1BoxCap560432_14_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560432_15_valid,leaf_relativeHlawka320Band1BoxCap560432_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_17_valid⟩,leaf_relativeHlawka320Band1BoxCap560432_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560432 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560432.orders model_relativeHlawka320Band1BoxCap560432.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560432,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560432.orders model_relativeHlawka320Band1BoxCap560432.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560432.orders model_relativeHlawka320Band1BoxCap560432.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560432.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560430_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560431_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560432_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560432_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560430_6_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560432.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560432.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560432,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560432.signs i (model_relativeHlawka320Band1BoxCap560432.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560432 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560432,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560432 valid_relativeHlawka320Band1BoxCap560432
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(105/32 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560430 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560431 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560432 p ha hb X h he ht

#print axioms solution
