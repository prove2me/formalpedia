-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_329_332_333_337_3d1_151d50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-12T01:53:24.792091+00:00
-- url     : https://prove2.me/submissions/67ff9c1d-f77f-4129-91e3-e44a6cef9c07

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem ordinary_pair_projection {r p b loss : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℝ)
    (growth : ∀ i, coefficient i * lpNorm p (P i) ≤ lpNorm r (P i)) :
    ∑ i, coefficient i * lpNorm p (P i) ≤ loss *
      (lpNorm p (pairOrbitRow P 0) + lpNorm p (pairOrbitRow P 1) +
        lpNorm p (pairOrbitRow P 2) + lpNorm p (pairOrbitTotal P)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < p := hr₀.trans_le hrp
  have loss_exponent : 1 / r - 1 / p ≤ 1 / r - 1 / b :=
    sub_le_sub_left (one_div_le_one_div_of_le hp hpb) _
  have factor := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    loss_exponent).trans loss_bound
  have bound (v : Fin 3 → ℝ) : lpNorm r v ≤ loss * lpNorm p v :=
    (lpNorm_lower_exponent_bound_three hr₀ hrp v).trans
      (mul_le_mul_of_nonneg_right factor (lpNorm_nonneg p v))
  have ordinary_bound := ordinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have deficit : 0 ≤ hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap, pairGapSum, pairGap] at ordinary_bound
    linarith only [ordinary_bound]
  rw [pair_orbit_cost_eq_deficit] at deficit
  simp only [pairOrbitCost] at deficit
  have mass : ∑ i, coefficient i * lpNorm p (P i) ≤ pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ growth i)
  simp only [pairOrbitMass, Fin.sum_univ_three] at mass ⊢
  simp only [mul_add]
  linarith only [mass, deficit, bound (pairOrbitRow P 0), bound (pairOrbitRow P 1),
    bound (pairOrbitRow P 2), bound (pairOrbitTotal P)]

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def ordinaryPairProjectionRow (coefficient : Fin 3 → ℚ) (loss : ℚ) : Row 16 :=
  asRow ((fun t ↦ coefficient 0 * pairNormForm 0 t) +
    (fun t ↦ coefficient 1 * pairNormForm 1 t) + (fun t ↦ coefficient 2 * pairNormForm 2 t) -
    (fun t ↦ loss * (rowForm 0 + rowForm 1 + rowForm 2 + totalNormForm) t))

theorem ordinaryPairProjectionRow.sound {r p b : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℚ) (loss : ℚ)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (growth : ∀ i, (coefficient i : ℝ) * lpNorm p (P i) ≤ lpNorm r (P i)) :
    (ordinaryPairProjectionRow coefficient loss).eval (chartPoint p (pairOrbitRow P)) ≤
      (ordinaryPairProjectionRow coefficient loss).bound := by
  have projection := ordinary_pair_projection hr hrp hpb ordinary loss_bound P
    (fun i ↦ (coefficient i : ℝ)) growth
  rw [Fin.sum_univ_three] at projection
  simp only [ordinaryPairProjectionRow, asRow_eval, asRow_bound, dot_sub, dot_add, dot_mul_const,
    dot_pairNorm, dot_row, dot_totalNorm, pairOrbit_pair_eq, pairOrbit_total_eq, Rat.cast_zero]
  exact sub_nonpos.mpr projection

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP301D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234893413842, 10234893413845), (10471591662499, 10471591662502), (10710080951964, 10710080951967),
  (10950347798756, 10950347798759), (11192379018447, 11192379018450), (11436161714769, 11436161714772), (11681683269281, 11681683269284),
  (11928931331538, 11928931331541), (12177893809740, 12177893809743), (12428558861840, 12428558861843), (12680914887063, 12680914887066),
  (12934950517829, 12934950517832), (13190654612051, 13190654612054), (13448016245777, 13448016245780), (13707024706173, 13707024706176),
  (13967669484812, 13967669484815), (14229940271256, 14229940271259), (14493826946924, 14493826946927), (14759319579218, 14759319579221),
  (15026408415895, 15026408415898), (15295083879679, 15295083879682), (15565336563095, 15565336563098), (15837157223514, 15837157223517),
  (16110536778393, 16110536778396), (16385466300714, 16385466300717), (16661937014596, 16661937014599), (16939940291080, 16939940291083),
  (17219467644079, 17219467644082), (17500510726480, 17500510726483), (17783061326394, 17783061326397), (18067111363546, 18067111363549),
  (18352652885799, 18352652885802), (18639678065804, 18639678065807), (18928179197773, 18928179197776), (19218148694369, 19218148694372),
  (19509579083697, 19509579083700), (19802463006416, 19802463006419), (20096793212937, 20096793212940), (20392562560728, 20392562560731),
  (20689764011703, 20689764011706), (20988390629704, 20988390629707), (21288435578066, 21288435578069), (21589892117262, 21589892117265),
  (21892753602626, 21892753602629), (22197013482151, 22197013482154), (22502665294353, 22502665294356), (22809702666210, 22809702666213),
  (23118119311163, 23118119311166), (23427909027179, 23427909027182), (23739065694873, 23739065694876), (24051583275694, 24051583275697),
  (24365455810156, 24365455810159), (24680677416136, 24680677416139), (24997242287209, 24997242287212), (25315144691042, 25315144691045),
  (25634378967834, 25634378967837), (25954939528798, 25954939528801), (26276820854690, 26276820854693), (26600017494377, 26600017494380),
  (26924524063455, 26924524063458), (27250335242891, 27250335242894), (27577445777719, 27577445777722), (27905850475762, 27905850475765),
  (28235544206389, 28235544206392)
]

def supportGrid310SharedP301D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP301D100N64[i.val]!⟩

theorem supportGridValid310SharedP301D100N64 : supportGrid310SharedP301D100N64.Valid (301/201:ℚ) (301/201:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay91_supportWords : Array ℕ := #[270099753438729747032014935452684334875857766935488586960371494940438449545501339051853649487783613539464915886628971120112320406802866343119587663713450692960096523645271769974487282110461510913606553992593149399618684717572026761213275715477177009900938618435353401010442642787305052315065537353063439323129342742997766644132481645763949448814139104245125773941478816359036898185159258266296773096353846874198714,
  231336190975471806159365254687959241834021051080667743821297766796208585008902625439379864853882438886263588317186473790918586734226950156878063679405043448566737953969054418355232513299479969323385358551161526389173823178509184654953507092556318422223130949054617601183330491117730819764433212488469112620952733530577791368033210562199096651424221042839068446044034308335756946660182371929060165791551932137858385,
  136507669171278686199167765748555574997601122076745768886428170091490714625549441896547136895302458960158478985146370829338936236201019313459081413853431837582544135256056073918225313517480353256244985470241057715981981276933707923284338070735910197211765068077343252705877877992897339802234940610477958466435041620070585307986111819228235810029461624998635986660442714758283938919944363889726985255687870244947413,
  652502124638713268707124310226201725129710937203378685697814832308031640986590849262538944351464801385396565149791338859258390762460120254250007024149370933643598400500010203155525793617888238801399844900387663052977981864713297157628767808386835542107691446026080900577723717276598458206430132715769733335324518629492529077260328102879986239539361813069811582416642892347488149350671783738168543909116123721091541,
  26451175621426253387975140973247778018145500236351882935073392903087935346566696535262616055325686149535050964155357776704975296645837784621510811325721741241067996889511947246375299645820259471096299887482105007085885551415459707330032524067402594425276186543862884699022846704433282218307459563764152222926318173201216831425278360094167812844498504459207326278315662595205877577466129327073379482222965939094662,
  186277243605315176029154198630750744442861717395973761156420310195815933191626923267531129224007892477386259264416187578379730875980532906839825129719045875187895891459495383925765681694613114546357930972585359436633578393001190820673003612500639938546494112508397227666379190411866994904185177038102090123136590851905672266738847367936827895279441735483253831405691984000407436610523293214223429218640020839093416,
  171798585130322413609918435317098462278522815921170586060287919692776636186948413147042367149425062283227130411145434893434485669]

private def localReplay91_model : ClippedChartReplay 64 101 15 1 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay91_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ)]

private def localReplay91_tree : ClippedChartTree 101 15 1 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090028059348238436759038664881889916385657644751329798555108028832426648574415932160076911054306601905919716402450003647695816064772750561995237428686666316402350949553231198786670542187115143563801264272108270080098015754563348823413896882204802 (-1779496455918255528843/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087822222870592273470278033245560745137562464346410887145316429780935188955679543043794399624590181522671193906819573712345149035534428830138184497230394579837613891550214390831468936053096776965703964673947179285046188600702365901935719506440322 (-222278272238634159/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3090020115034168022462373599287862503092019958309546174228955562608261765178601678856066338671350220666262914393769847562002425302916163474067337146684144116690186198109540982990487754430035022022461535440643446392109381316214286967001310416613506 (-88974595527552783/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3078882134613571630037164780158083691023774083563262396342260761033947459615949476601176412227630319222205032904679486512262980964124010156044900374097163351575730769790701258212070231801171065050539558665373952608163207751827292624059333456941186 (-221634715445332797/62500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3079032529595350805189655520238648794620044121444377756521906244067651803197876596397158187034984312526641849538415369262165957185743885438498124606931052426931118484754949246907193189820163566067012344300962988307130736983642455964839285385580672 (-55411384413882651/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3071739336715525668249158528996675297733057043037485639877437188745186891584348872525679599881563322487717433353966864007432528446488015444587173038428234219508050426105279131776510214348237974531693356322638127977499810296522327457575949141557378 (-442241071839650559/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3070749891933253178063284297791935763566077016618030909445843679358887031321795796272367409634446211149012712504259958293474257131880801377642708685581003412652212467168772396238219958903826614528616742137016530815701438729026200765851925534118018 (-442098620857513233/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3081737659700589352758578690494329024713513969047721524657202717438176653533276922618402840356744614425172585358713730265491157750939214795102134644468363948495062488521180511090167574552652758317007801002637427101527801323276688348238983126188294 (-887361064136633487/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3064749512445465464787835055546839482102795855289531858372739326737718116904187023104349395309252210730090234393478378444107823218141218044400490226753743178051895862288967988707562750628608502436907309967634259165438859096053612748685018095550726 (-55154343385270054737/15625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3055162548647661527238633429957802536702282198166403408257183922993538225618921575190694731169747578803968347358128508290506766058594233538365012216982477536132580765282770168743173279514256086146473867711202375751622122024541698681113550721966343 (-219927254651933138361/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2910274851898428214964530550399457519637272256044793140251276163404688991141709927094171612715331323905702030686556884101045641670250687926205798600972045716787081877247941444779533672843586215047050987247133697020091533207868451261399592877256833 (-885447172036505547/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2770699218428377381122181607712403337437874901909703730148378706426511604713595670371514251057950614285890076722310700778973429471918573956895937681010413844933346811033698879043221781099764094938593062305799662519390944210336321699505887823921419 (-222390854202028194717/62500000000000000000:ℚ) true)))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2915366063246452239734392969232979299218406536107149600562647387674513673136164677612332455006886099191283709705097264959384068789278449621383391736764476602816775042040415636147454677597097481163491226401840448525290560175292275567771065210589312 (-839455748531259471/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741214560952751320545162408502157760251543728800931287065619724186032825890796785879241517814926665254283493189685498955179011139537040437546936626979201172259656098181476362647140081158362471176767936244219951399015068982566083670297171232424206 (-109964034606358539/31250000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976953329223618895829220367992788918653553071868925257948488381705415426000254282339964123172551308885302442579459573778973418226106679809470977275654159707356060551267555178524184468006844406462546849061524068646754210717415406372297297303777409 (-342875717989671/100000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2704127220958662146031229820022418318601281853107337334012778326971066446441435796301075879675611266228370971866026958231706160107773933824408455803207560877039209944287404353038242207207478532409692714373708587591884729276908362130619626464542850 (-439185545880263013/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2228895514150422065749622421954514057421723719062784459475763795087066962344688720464424556914982610359795212483101679399660255935129138971792919561555952351500455281576709984854431341543196366204315161540108823125007770310662249572431386765033741 (-439695870564396447/125000000000000000:ℚ) true)))

private theorem localReplay91_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay91_model.capPower j) (localReplay91_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay91_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤101) (j : Fin n) :
    Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay91_supportThrough32 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough64 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough96 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough101 : ∀ j : Fin 5,((localReplay91_model.core.support (localReplay91_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay91_model.core.support (localReplay91_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_support_checked : ∀ j,((localReplay91_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay91_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay91_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay91_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay91_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay91_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay91_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h101 : j.val<101
  · let offset : Fin 5 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay91_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay91_supportThrough101 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay91_tree_checked : localReplay91_tree.check localReplay91_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay91_model.core.parameters p X localReplay91_model.core.orders localReplay91_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay91_model.core.signs i (localReplay91_model.core.orders i 0))
    (bank : ∀ j,(localReplay91_model.bank j).eval (chartPoint p X)≤(localReplay91_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay91_model.core.orders localReplay91_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay91_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay91_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay91_model,asRow,Row.eval]
    simp
  exact localReplay91_tree.sound ⟨hCore,localReplay91_cap_checked,bank⟩ ranges localReplay91_tree_checked

theorem exclude300Mixed329Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay91_model.core.orders,localReplay91_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay91_model.core.parameters.k:ℝ) (localReplay91_model.core.parameters.A:ℝ)
      (localReplay91_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay91_model.core.orders localReplay91_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay91_model.core.orders localReplay91_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay91_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay91_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay91_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay91_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay91_model.core.parameters.firstTail:ℝ)+(localReplay91_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(3 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(301/100 : ℝ))≤(((2082629011411/2000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(301/100 : ℝ)=(60100/1631119 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2082629011411/2000000000000:ℚ)) (p:=(60100/1631119:ℚ)) ⟨3, 2, 1⟩ ⟨2082629011411, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay91_model.core.signs i (localReplay91_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(301/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay92_anchorFacts :
    (3427/3125 : ℝ)<cyclicRatio (301/100 : ℝ) (8723/10000 : ℝ) ∧
    scalarEnvelope (301/100 : ℝ) (418803/500000 : ℝ)<cyclicRatio (301/100 : ℝ) (8723/10000 : ℝ) ∧
    (138841/200000 : ℝ)*(3:ℝ)^(1/(301/100 : ℝ))≤1 := by
  let v0 : ℝ := (301/100 : ℝ)
  have h0 : (⟨(301/100:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (301/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (8723/10000 : ℝ)
  have h8 : (⟨(8723/10000:ℚ), (8723/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8723/10000:ℚ)
  let v10 : ℝ := (1277/10000 : ℝ)
  have h10 : (⟨(1277/10000:ℚ), (1277/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1277/10000:ℚ)
  let v12 : ℝ := (11277/10000 : ℝ)
  have h12 : (⟨(11277/10000:ℚ), (11277/10000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11277/10000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/301:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (418803/500000 : ℝ)
  have h16 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (418803/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(265133293987/400000000000:ℚ), (3314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8723/10000:ℚ) (6628332349675,6628332349678)) (right:=powerIntervalFromScaled (8723/10000:ℚ) (6628332349675,6628332349678)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(10200104123/5000000000000:ℚ), (20400208249/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1277/10000:ℚ) (20400208246,20400208249)) (right:=powerIntervalFromScaled (1277/10000:ℚ) (20400208246,20400208249)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(10069555500567/1250000000000:ℚ), (80556444004539/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80556444004536,80556444004539)) (right:=powerIntervalFromScaled (2:ℚ) (80556444004536,80556444004539)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(586610370883/1000000000000:ℚ), (5866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (5866103708830,5866103708833)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (5866103708830,5866103708833)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1065133293987/400000000000:ℚ), (13314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(10200104123/2500000000000:ℚ), (20400208249/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(20149311105257/2500000000000:ℚ), (80597244421037/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(1586610370883/1000000000000:ℚ), (15866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(1586610370883/2000000000000:ℚ), (7933051854417/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(3461388108187/2500000000000:ℚ), (865347027047/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1065133293987/400000000000:ℚ) (13845552432748,13845552432751)) (right:=powerIntervalFromScaled (13314166174839/5000000000000:ℚ) (13845552432749,13845552432752)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000841190559/2500000000000:ℚ), (31255257441/15625000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20149311105257/2500000000000:ℚ) (20003364762236,20003364762239)) (right:=powerIntervalFromScaled (80597244421037/10000000000000:ℚ) (20003364762237,20003364762240)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9259583651767/10000000000000:ℚ), (9259583651771/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1586610370883/2000000000000:ℚ) (9259583651767,9259583651770)) (right:=powerIntervalFromScaled (7933051854417/10000000000000:ℚ) (9259583651768,9259583651771)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7223751041857/5000000000000:ℚ), (7223751041861/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7202479802603/5000000000000:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14404959605206,14404959605209)) (right:=powerIntervalFromScaled (3:ℚ) (14404959605206,14404959605209)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(1624447294679/1000000000000:ℚ), (3248894589359/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1353706078899/2500000000000:ℚ), (5414824315599/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(1955438160339/5000000000000:ℚ), (1955438160341/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2776248958139/5000000000000:ℚ), (2776248958143/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(740416348229/10000000000000:ℚ), (740416348233/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3044561839659/5000000000000:ℚ), (3044561839661/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2741614572001/2500000000000:ℚ), (2741614572007/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(81197/500000:ℚ), (81197/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(740416348229/5000000000000:ℚ), (740416348233/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(5483198756603/5000000000000:ℚ), (10966397513267/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2741614572001/2500000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(10966397513267/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14404959605209/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8723/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num] using ((by norm_num : (3427/3125 : ℝ)<(2741614572001/2500000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (10966397513267/10000000000000 : ℝ)<(2741614572001/2500000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(138841/200000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay92_rateCell0 (p : ℝ) (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ)) :
    0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (8723/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (8723/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (8723/10000 : ℝ) := by
  have hpI : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8723/10000 : ℝ)
  have h6 : (⟨(8723/10000:ℚ), (8723/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8723/10000:ℚ)
  let v8 : ℝ := (1277/10000 : ℝ)
  have h8 : (⟨(1277/10000:ℚ), (1277/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1277/10000:ℚ)
  let v10 : ℝ := (11277/10000 : ℝ)
  have h10 : (⟨(11277/10000:ℚ), (11277/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11277/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/151:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (418803/500000 : ℝ)
  have h14 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (418803/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/301 : ℝ)
  have h18 : (⟨(100/301:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/301:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45451:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3309641390411/5000000000000:ℚ), (3314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8723/10000:ℚ) (6619282780822,6628332349678)) (right:=powerIntervalFromScaled (8723/10000:ℚ) (6619282780822,6628332349678)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(19984648299/10000000000000:ℚ), (20400208249/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1277/10000:ℚ) (19984648299,20400208249)) (right:=powerIntervalFromScaled (1277/10000:ℚ) (19984648299,20400208249)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(10069555500567/1250000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80556444004536,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (80556444004536,81116758383204)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2927858870373/5000000000000:ℚ), (5866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (5855717740746,5866103708833)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (5855717740746,5866103708833)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13309641390411/5000000000000:ℚ), (13314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(19984648299/5000000000000:ℚ), (20400208249/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(40298206650567/5000000000000:ℚ), (40578779399851/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7927858870373/5000000000000:ℚ), (15866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7927858870373/10000000000000:ℚ), (7933051854417/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6914543253321/5000000000000:ℚ), (865347027047/625000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13309641390411/5000000000000:ℚ) (13829086506642,13843989007943)) (right:=powerIntervalFromScaled (13314166174839/5000000000000:ℚ) (13830643076866,13845552432752)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957426636629/10000000000000:ℚ), (20049458589153/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40298206650567/5000000000000:ℚ) (19957426636629,20003296232112)) (right:=powerIntervalFromScaled (40578779399851/5000000000000:ℚ) (20003330458458,20049458589153)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4628784739769/5000000000000:ℚ), (1852388514147/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7927858870373/10000000000000:ℚ) (9257569479538,9259934555807)) (right:=powerIntervalFromScaled (7933051854417/10000000000000:ℚ) (9259583651768,9261942570735)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14414323107411/10000000000000:ℚ), (1449803541219/1000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14387560751037/10000000000000:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14404959605209)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14404959605209)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(126756658273/78125000000:ℚ), (3248894589359/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2704142043157/5000000000000:ℚ), (5414824315599/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(30516817317/78125000000:ℚ), (3915532897273/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(550196458781/1000000000000:ℚ), (5585676892589/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(147611485853/2000000000000:ℚ), (371215260231/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-136621877543/1000000000000:ℚ), (-1366218775429/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨8723, 5000, -1⟩ ⟨8723, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-905575210593/10000000000000:ℚ), (-904338841503/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2734837135991/10000000000000:ℚ), (-680514978231/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-16052960781/156250000000:ℚ), (-1022241977897/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9790507767407/10000000000000:ℚ), (9793906818773/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13309641390411, 10000000000000, 1⟩ ⟨13314166174839, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10821296308757/10000000000000:ℚ), (-1351593718163/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20580715159437/10000000000000:ℚ), (-5145178789859/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨1277, 1250, -3⟩ ⟨1277, 1250, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-41985087517/10000000000000:ℚ), (-2056491771/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-41985087517/5000000000000:ℚ), (-2056491771/250000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(2233498881507/400000000000:ℚ), (11245170473897/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(55753501862641/10000000000000:ℚ), (11228718539729/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(167818040606549/10000000000000:ℚ), (42388412487477/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10339027139833/5000000000000:ℚ), (21037369158899/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(652146579857/312500000000:ℚ), (2093807342651/1000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨40298206650567, 40000000000000, 3⟩ ⟨40578779399851, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-65004786711/2500000000000:ℚ), (6747144139/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(41206644481/2500000000000:ℚ), (86686570689/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(64383776863/10000000000000:ℚ), (67884823857/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(2213982877/625000000000:ℚ), (18959134599/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6084467102727/10000000000000:ℚ), (47608182683/78125000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8770347475511/10000000000000:ℚ), (8834881516137/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(527636529923/500000000000:ℚ), (1373746864029/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(1851022283279/2000000000000:ℚ), (9709512621489/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9290535142427/10000000000000:ℚ), (9747430890687/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(3027161432551/10000000000000:ℚ), (3119978634841/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(29777560136723/10000000000000:ℚ), (3219990445793/1000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1772074561277/10000000000000:ℚ), (-443018640319/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨418803, 250000, -1⟩ ⟨418803, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-129939664453/1250000000000:ℚ), (-518838422319/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-627868458637/2000000000000:ℚ), (-78085182559/250000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(3495508473403/5000000000000:ℚ), (7003416533349/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (6991016946806,7003416533349)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (6991016946806,7003416533349)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-627868458637/2000000000000:ℚ), (-78085182559/250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7927858870373/5000000000000:ℚ), (7933051854417/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-247492918999/1250000000000:ℚ), (-1968603861211/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-232202097541/1000000000000:ℚ), (-1157736410749/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7927858870373, 5000000000000, -1⟩ ⟨7933051854417, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(167764734753/5000000000000:ℚ), (353417114199/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(81197/500000:ℚ), (81197/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(75168686903/500000000000:ℚ), (188010487729/1250000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(630532741/125000000000:ℚ), (5315689921/1000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(630532741/125000000000:ℚ), (5315689921/1000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(54472876889/10000000000000:ℚ), (13780076943/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(54472876889/5000000000000:ℚ), (13780076943/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1143920936741/2500000000000:ℚ), (4879207988071/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (418803/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(1449803541219/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1852388514147/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (29777560136723/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(4879207988071/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(418803/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (1449803541219/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1852388514147/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(29777560136723/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (4879207988071/10000000000000 : ℝ)≤(29777560136723/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary301d100To151d50 (p : ℝ) (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ)) :
    1<affineFrameK (301/100 : ℝ) (3427/3125 : ℝ) (0 : ℝ) p ∧ affineFrameK (301/100 : ℝ) (3427/3125 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (138841/200000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (301/100 : ℝ) (151/50 : ℝ),
      0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (8723/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (8723/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (8723/10000 : ℝ) := by
    intro x hx
    exact localReplay92_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay92_anchorFacts.1 localReplay92_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(301/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(138841/200000 : ℝ))).trans localReplay92_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP151D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234502594013, 10234502594016), (10470798066040, 10470798066043), (10708872646553, 10708872646556),
  (10948712876500, 10948712876503), (11190305595822, 11190305595825), (11433637932558, 11433637932561), (11678697292496, 11678697292499),
  (11925471349342, 11925471349345), (12173948035360, 12173948035363), (12424115532472, 12424115532475), (12675962263775, 12675962263778),
  (12929476885461, 12929476885464), (13184648279106, 13184648279109), (13441465544312, 13441465544315), (13699917991687, 13699917991690),
  (13959995136126, 13959995136129), (14221686690400, 14221686690403), (14484982559013, 14484982559016), (14749872832327, 14749872832330),
  (15016347780938, 15016347780941), (15284397850281, 15284397850284), (15554013655465, 15554013655468), (15825185976315, 15825185976318),
  (16097905752616, 16097905752619), (16372164079545, 16372164079548), (16647952203286, 16647952203289), (16925261516813, 16925261516816),
  (17204083555843, 17204083555846), (17484409994933, 17484409994936), (17766232643732, 17766232643735), (18049543443372, 18049543443375),
  (18334334462993, 18334334462996), (18620597896389, 18620597896392), (18908326058786, 18908326058789), (19197511383726, 19197511383729),
  (19488146420070, 19488146420073), (19780223829095, 19780223829098), (20073736381705, 20073736381708), (20368676955732, 20368676955735),
  (20665038533324, 20665038533327), (20962814198430, 20962814198433), (21261997134366, 21261997134369), (21562580621459, 21562580621462),
  (21864558034771, 21864558034774), (22167922841898, 22167922841901), (22472668600837, 22472668600840), (22778788957923, 22778788957926),
  (23086277645832, 23086277645835), (23395128481641, 23395128481644), (23705335364961, 23705335364964), (24016892276111, 24016892276114),
  (24329793274362, 24329793274365), (24644032496224, 24644032496227), (24959604153793, 24959604153796), (25276502533141, 25276502533144),
  (25594721992752, 25594721992755), (25914256962015, 25914256962018), (26235101939745, 26235101939748), (26557251492760, 26557251492763),
  (26880700254490, 26880700254493), (27205442923632, 27205442923635), (27531474262836, 27531474262839), (27858789097433, 27858789097436),
  (28187382314194, 28187382314197)
]

def supportGrid310SharedP151D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP151D50N64[i.val]!⟩

theorem supportGridValid310SharedP151D50N64 : supportGrid310SharedP151D50N64.Valid (151/101:ℚ) (151/101:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay427_supportWords : Array ℕ := #[261154680254178828582238860214301865215399743415695327293242561824619109816903062978507768366964406304210387112677213124018355146503994939546770559404751299906226331379569696710804599979942612084996168876055312726804913710296901005982499393899480800727486248886939589444327661951290555138228444333852651023840284386452082546481689230322682812482120729680556594999954798393329400244028002172174281573226794848043438,
  250982888969744240628717030303204683977107335433992683666557895804100373132536695161373407075733246044191639303763481397782850535817894232193780754030948123266024600111133268294394945467451487884222846493209395805577866374773057996524406874409878035646939118192994332409343350648613530258526578864346362281761891094678149457075320109353447910707185234339903592642580081390251660158541149354784306064486967318851102,
  499074541170695968903490466231788016329531522794843018179480037851373805891441413117514099277169160253624013367044927804673003923833859260714942638423878229223714040536941703202963527313624935202547442918796003260490971127129547813522013153872190473921181185874977254921614223835919842247658204912567543461528263574572158637078245483337033417439747023670533347272801282963238184277874044379485696317079055304510929,
  50931639972572556932589128252299205926724219007379495878986778639248144007182707305911142970880835607776339201761487720972697121279728045007934749467788992892713202643877541773439412792715162366851851487681178961573139803708085584702511351860658552360996978186000763959342445097515164542329098276645215660812354113145095715482287284925970965544742853705560100977880133185785320136394854124659718748298774569516576,
  202676129232253569084567404416623134834592666943212891176709158491197302076386014370379231462332067333794092016879689278918858800714687880291484692173235509044228670436665743716509800661880425003361160260999662271759278061016041205195163560968641063564950221281061385144085834300272637049408782393400050596005270185532460026844896676380814467305075602136385683299775647757233814616907836708555736333667068494357485,
  21361836230294116778512968395478928923918504403577520986165797641601109096331655735467450839970606481375991775728075147298514030610481421904911441504342683748020309481140166154785295515165205900019367480034860083025624031015133739068864830308084273814950218964311179396060668144957650357897123975404303642314526]

private def localReplay427_model : ClippedChartReplay 64 92 16 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay427_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8430783593949/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7431445691297/10000000000000:ℚ),(64476216293/125000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4433860706817/5000000000000:ℚ),(394927687267/1250000000000:ℚ),(317134497207/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7748211279829/10000000000000:ℚ),(586709897621/1250000000000:ℚ),(35743921111/625000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(278681102753/400000000000:ℚ),(702814428239/1250000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(317134497207/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6690279159817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(6690279159817/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(6690279159817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6690279159817/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay427_tree : ClippedChartTree 92 16 0 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107044389383113984468864676496687032103273459279474238793691789352162591738237715806767145593348186467524809045402183136782006960727136449435994143976070684174097376255829617862382515513625189747886186579254965879513776114263372518285857243500674 (-447323967670073199/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3105268952399565906307342834999730204769441265885238283422055620791648379334535600089261463164514624029743329563972286047829600879879752155417292876937822249627039497803200970555536973190130829371722093382253660054291219645870260777237227780726912 (-447068353765694361/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3107580331043157018407367665245200052315217498673733848485522167831422241339132238998232403130071336105893339619219241152447517226626069169779380544868692508803781546553813250223934254180082378070853712518492445091238223495270189124483486245527682 (-894802256571051843/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3095557562410566266922563374132595675686613884360229504125653375090784586494611617166174595701449499051752428601598831107032024944162588041957652842896670461834733658410339100184861875792248473119945759469061911321732527512532170588714954295980162 (-891340411863120999/250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3095702279161304972771025951901757011552276275558935223454574637394467071667475616531703638411312919705446836000286321678430203558042985871698258201035056119236442382219673653186157872310107760130737745419516664740799182349647973261611673810497666 (-222845522064271335687/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3089675279709649107713396703339886367682474534109675998814333586765247368300942422543238820858841148484643990651070856305606920778476294849495439898986907130366997358824978347144620139548699780333547905165547166343753178033363607342127540651708546 (-889646647097171139/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3104816751623904897216929260648107123329216322213100032498935772749993735776454812860568817375428553877881237197803111414640942520524975635686429840905187894655717663862851882551300363755457018235734117627289878966539106559603219670367683688845442 (-894006519081903249/250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3101824792710326725279560808522080824881132120860473861275253559950883726455974060761672698560674661343612043158448995167052556202814877855667111245291255536669127411390273683648194670615278980545095803852816573531869984713437469794350379599061122 (-446572501138511811/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3097351961560158798503751556160956651308140969076683259606385243558635431494934903604742214942595101496396816105801391954139737190889301659790799519739719870665846553219765072773717308710972034344020802842192268654941233261709114053782993202315528 (-222964271128559585469/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3066237287118869772345816590623328326176015691579228754590497442208499375750285761779271828035673463091328611784865144839675379765356430811778811294097810329835648084877594126900899224513676933072656461657027917201031178096911155302735804747272321 (-88289786822228657589/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2927888880867645126304071814007809532986301213371310835303232502439587619925641335644643824632923650584910088543367084800925494525487824792865090992610932939098294508796373352315069407819150369706524169747896808148539929263439352885979248086483212 (-445768920553405101/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2817244642003810830849754796915492134809741994391482033674124541181338954056021496491251836416580337918936919322235427724258048129340247048673271596585760587203024220028711515403522204156456959967581216591219490086398297380324651669690613173846285 (-447087038338850873991/125000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2928836728700506795399773014928082883133286004356641928854930410835955505666925821899438313691440844689352226271948198748526328712302949920399598001990075788326176564529071294771005168145511235576661849985873077587315326324556188130193758833533058 (-21083362531983357/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2753820259909591628045314788827124778245120563651359326738530598376400786195590797979536305269558158007718016132636998655965597948070286111626549629104548770283824210259135218273574015675745714910651048119532235725630699354702759848139944625176841 (-353825604120107768313/100000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2982542792321980685232201896499859031992516759453377821097592373539594545878924343405531133401488618851251122662976136046281732880752929967848389471740436606196209125260340540506778013773762167536863097559515345110876272803114732220973464742502529 (-429399362024966223/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2718232051050987849015075492697599637462438834203797704927966164899087937016417842369912753277873415948805846929002003335164175116800214678903787558401017650766168132264693370878121762483915790853923102668474030227994779086875650137387388195356802 (-220762448859368883/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2243039570921403581823048450871594894286354611391298187962740349885120053315807321064693574177461788706757369896962083090669982348609551474303274794737485335285182862845869508669603660133815923182949731256163242776518971594823618453656602460291343 (-441601346662531857/125000000000000000:ℚ) true)))

private theorem localReplay427_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay427_model.capPower j) (localReplay427_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay427_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤92) (j : Fin n) :
    Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay427_supportThrough32 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough64 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough92 : ∀ j : Fin 28,((localReplay427_model.core.support (localReplay427_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 28,((localReplay427_model.core.support (localReplay427_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_support_checked : ∀ j,((localReplay427_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay427_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay427_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay427_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay427_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h92 : j.val<92
  · let offset : Fin 28 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay427_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay427_supportThrough92 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay427_tree_checked : localReplay427_tree.check localReplay427_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed329Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay427_model.core.parameters p X localReplay427_model.core.orders localReplay427_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay427_model.core.signs i (localReplay427_model.core.orders i 0))
    (bank : ∀ j,(localReplay427_model.bank j).eval (chartPoint p X)≤(localReplay427_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay427_model.core.orders localReplay427_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay427_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay427_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay427_model,asRow,Row.eval]
    simp
  exact localReplay427_tree.sound ⟨hCore,localReplay427_cap_checked,bank⟩ ranges localReplay427_tree_checked

theorem exclude300Mixed329Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (329:Fin 409)).1 (representativePattern (329:Fin 409)).2) : False := by
  rw [show representativePattern (329:Fin 409)=(localReplay427_model.core.orders,localReplay427_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay427_model.core.parameters.k:ℝ) (localReplay427_model.core.parameters.A:ℝ)
      (localReplay427_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay427_model.core.orders localReplay427_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay427_model.core.orders localReplay427_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay427_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay427_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay427_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay427_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay427_model.core.parameters.firstTail:ℝ)+(localReplay427_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay427_model.core.signs i (localReplay427_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed329Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[921047417361136261919853478475676165420201414745971153829542320244388312748692059919746130611979154649325591643915378304852536035940201399743127878639225818288674242046595371128824811805971959989599225083473526805643087053388715201282054678651525085071012089203629380119630173689723902206786735928587656317582291547003505265350410768187112863142910566231325840704595647022234171514329502871518914464926834253848226,
  971555520353886257696333460895861840775721843713804497426664601137501284770876326101573830205905235883560764322684903010757630224215181086031030356070487295504550725159664682603901806454995167454468696115507968496593633042188305056633941507980484062884194329982472628333615476390399303451732868380846434593362960844803783636819141906275453302411727289141285966338760606649285484903686737356455319914531110404237223,
  860408960901010570838686996662227267179933256167966529619639321437090003216107300451466690710539084384752969148254491936507555034598105685436095178995511964182894282474803443009418660297381503901146410443296510924751558285774649693295329884811017525364945612165471481885427346858648810534426397584632833870246537168268165488361793986668781284114057166036533944951007278399990545712056328541489725885563989869022396,
  1039413987383215030351916757463019067944470897685605209255079739559298837023136135410827442603777291458532762109774969205095725189513708992482675345297073612379172026457282299997836020279475442220823997966069425123646022164811468841595642392505952958861610870610914086509204681037034631873907238115670649914139012796033506113158313352431809859434746815309748092571986289787200398120258274757023528336244542442295561,
  903168993294225089211433002482696859942132303721539511988303327881845623103582530759351645528865958384448568571745369530933215720681427406215132396309949274022910487628622512083120487148084218436504760472641047872606583405501195515177865300579885653214522514513875054121794604804778126841750715027402783584350389230019699634216588842238343391919235234900019990640769740712469795485647971483703481652514854444687850,
  669297717729628782248451426522976884778237136478071480247259246644770684060290083652099100532206377987554547909680204977478772101492007814383407708713184406703810242321358376111642680990006135230078186891473606850341311283469939503104428524161227052101872074864835346192752552295665490389909357471785089917630176499046571715966348042820410318669284077002782731570508435523686786715579342102644386244971337158712041,
  1077509513957203589742750325456122227033364011078129224646369139239358825984090968713904187092525952286459566956234063702529625431765869517925460477363018180670755264750428076919672436640343823673182832225430732578331905834769536738730537371017375833598076045637191024778761353504929729367070008587564950379567915393669150150655993849096642284805702517985727230082163522782589708225126047998508002235778407869489740,
  623019393629334804545289144916960941376089346798467103904803318527186710252354501381347437285790418886958521740990665867542989305296285077585601316235649938758526101874161937843860599073226464292174928404331052076809830943543296350503893353880156840417879303083169158415945978516633207301250569879806474840330701957021788291052552449394160379415726436701122987754347839562155315605021262615450667058854753482328216,
  22508382493594461386076986154723205940791949268123280326407660375725031214535231363451493069563295310878343540606007038385027011513667192873170592699347165979025817419517166772400757293534387801621820979753649522605613826943138529651826075555483717629993423541625936983447171666617818992278391674650439147699297]

private def localReplay428_model : ClippedChartReplay 64 140 25 1 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(162747173/125000000000:ℚ),(101700433/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9995121289023/10000000000000:ℚ),(5692446843/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 140 25 1 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090079033192945707370530270600367821920083615185822762444868162349066798484801534347487788813280990472814801743277829181478888294431215779609185522842239213302083040677936223910879230673717151690680462103569035312121319667681308010779464208810114 (-111220365079835185767/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090296811586200660704297418360234179018112730302380854813225013879423157273571680393779988123366406103621681947463305795864047645444923979781236042143677910451235537806902820590421510698758570230819733412488812150901054009076901129749085899587843 (-889825605154094949/250000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3090249692687337044861487445118329517360499678660244205180858149630838982367659801719801385713454450611325446275267479456577964590935398661419345432013541345102852158515303274032336685216853234462976869946674973999844911798465411842537028640964865 (-444906019786737537/125000000000000000:ℚ) true)))
  (.order 1))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090027277940296815016220804045981463052428414475189403125141975468563635530450678343310669432147907223913999779746324941500322908589311698906903515580263780898854975855581496486705116376884978198724718815563048782677579632480563461192318075424896 (-889748018650203591/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088085036408200901997643727995461029405828611715285355312848919959029289170853181869641694657636826936091837296261364564276259467740487234838012876738184184616436396583710345817894553746941973458059390205299887448424150949510624000510294561382661 (-889188760924640352567/250000000000000000000:ℚ) true))))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3062827431238256177839473040692718388184712133915095682284762605723710274881857645464442910819582885124396675890139598679450181298601923272611827554958682800354933190537474138037637883952091702648650291771000595396370470024382191314353443740451080 (-881916031529425299/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3028987831023881136263979658728834568571925068138496440397968558201902465662508810251954560630611278628795225092741512826374267144952673834751376564700276409003417492541204158500109635546941793029472668420557936682014509859186628679780785651056904 (-54510762207309321/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3085902043089373819439786782713681964450193747255368593656411969247588428920818331214857071373631477557384141264851623877450458866805478981903867968990131619815605988365978615655853846176334953952555561503833600917085579000604178388705168812015880 (-222140051163283197/62500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3088085635487622478522008389675534720062446839193879789348578380992513974928289278725365848041460991036040665893922980727463646799247297889895895393315166226373447061054438389353317555145712866868602510838131250025020324389057838226413047970873613 (-222297232239022478877/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3079335794017389829946298929685182316506020927577157786665498174525689283075587369432636173102950039232421102709104431761057511669546026075008289449427596062289347198554033661654864800903843243272662874654536037586658661567040587343735567946744075 (-443334738552580101/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3045396798712875028259887308197976522807443149171942053894178288115626863970116825824777374020152386562508875136474943792500165460070922722144980897281638315034253461396657106357325679030662675987952784987176824742873594119890442677485915885707394 (-175379406742727577/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3089369540829128364456374262675515786217366650086540134292876955240950945559737748107638882995250230520163036400751509298104952560037328247375789439468535344052714339414229985586614079069800176392111206188954512277155922339660373965275366559711503 (-222389652763789041/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996107617432967955995087805258021757051496457783605011330412899064118718231760534415917769956862547962772112820617184228323668122373296029605515907909988674356260697951988396417855457538238487424494226048110731534464804441178595054965830319722626 (-172540925717540487/50000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090157304221737911007706351967222340124182541031858335801870346515794693611514806120318297799083885747843928903144175092018280726499846812353007230192581215717833083841645070030576412216754197029602416951488895841215023139957437129157454534148364 (-222446362007194689/62500000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3087865330542023722850465022374390533588092794197274123799826251729466983844650178841026019106671478821368244213650417070802282729526010162930091466107256305698617878372483299212512784690576979414470593751607334229768754518996206484205921337475345 (-1778250940898367928201/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3017463835080256668270009998879175378749311275438006085453465884517531651161539359757787323811173585530177826982204243314352230132912685537044791946281705602481113816151153161502825905704270080732772468248914220240943071987148669470568032607641730 (-1737707916411471947733/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2883147311477894671079131018283135755129979268171083114501051979519739157723607736283452382626993004350714676722942496688853460564431045358182813072379019665696995983931919217185064455753880453264524514853926722570434435212540929011073486782062867 (-1764051773336500300389/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1460881113287557514184279331237610559748213904712059764541023758075383917918335122030734079868040895280583604209409741648512302614651697215533661211006474521259200097452558722190118709059149676767987834143713599340807598842501512521104033659617557 (-71136533868395871993/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2594389701823042259537590049558261573998390523365133728206363586206255384066748603714869513365904787562391444876510712233817126736707218592999045605134520327722594102132686680130011072062320356881573797633497158105383683276542673164785460109484305 (-878228664505304538933/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2035307609333612750668424005650708039365481579216119014023014196332577679288771182860771011238256465069003877442027371427066958263259663052262926224771950673794979827503451678295823195156224937086831630728308509488654357392697638961553075284811905 (-55458924933326075703/15625000000000000000:ℚ) true))))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤140) (j : Fin n) :
    Fin 140 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough64 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough96 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough128 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough140 : ∀ j : Fin 12,((localReplay428_model.core.support (localReplay428_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 12,((localReplay428_model.core.support (localReplay428_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay428_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay428_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay428_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay428_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay428_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay428_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h140 : j.val<140
  · let offset : Fin 12 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay428_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay428_supportThrough140 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed332Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(3 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(301/100 : ℝ))≤(((2082629011411/2000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(301/100 : ℝ)=(60100/1631119 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2082629011411/2000000000000:ℚ)) (p:=(60100/1631119:ℚ)) ⟨3, 2, 1⟩ ⟨2082629011411, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(301/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay429_supportWords : Array ℕ := #[885440563085633241886042216807425774520225019911552196066325273591559047857772555316862540597833558337321560898739963460363022918273109212010883178974810574903541597003916915822606816203998085028655610720426851363576496870381123015866774705498531945053108803825513292566007250796598140351099496454224681077069647658978800090938195144666460588685040889476079937090532105616757584996852754897122247590752545215524941,
  1004813406852250243757957555373240538803359954687260312673327758583653031175667900939157456762169163460022038626014572712228065436346740060037131730269545505372891134937623834939272998525863870503887811755793055699993605341939894440975602919419282193078797497381935492612347849118399087703314628843000391417690071545959550043296544957058944817729133684390907859397869552257791163046848481303500605965115829410744177,
  976606152703231951904136611549361748701850148579059278788036620172197357162051390055926527665478091067975469359422014339755401043662181116958302724791426483273615076470238380223286898039441494644967697390863165287010345522876857735980474266238256989339828925238413462445221005276641804631645365117890391055007692501502851002664646659753912903089485598086760292108115579938450403502952816806496124153248789594113903,
  1039980552010088832257237061965981501448627021413423883212643587862256234879320996591515761045314063442667158083582207060980218659979359662413556939788939885625423289070489137431509268255289711513095026475275676810695515146433902984545928606972060119078749222737404375207268361995094288901703944829368612851532353697563785982076837587363257204623112815971543645132094965889108917431271722423900325366091298277671649,
  609704817744720427129798959639246174808922870676613880118827913703630461109703253368806431208518793741261299067681117862169947512154945455547400729839311723187330108754689623300385462403205408681771843758730655875843217331936265574691772609035260687659232571140550339031276743365454628042442203953890715599416308356252601990293273976930986138808336584533848989006892391271326319550028187188301334363329236599433259,
  657592173421455041997857494020128093952963180369592992863253027944552827416107219965181950701325719516176131340050816535981571929127615692081084716332342750138491043638231078463312120195448494671928486071044531594898481059189348016528185750919344565656695519431873430386981490460374155551064086866566485557198763728583087021836428343755660993362141998702795368202398350115252404632524279261817005815853923053814492,
  602508534633355341020269725762502120158921241937804954365004094356639678967444183838799983069860899883839754080924496198289623189431760222808989066729038034441055944378646959255666922404214366114502984936715117715008665009670904051776770797287156530490528129377591217916133844159311508161337849138377936709909201309622944388981137890934749713808914808326466177617356982381187682594892492266117213171489440049483223,
  800046174644626425599581135277677057784479841153258310055214146162133560328337989140743349087913320165459341299997753747410464651643923201069901102457586323352100350806831875551164755124229270034373856774526834615507321073235981956426296393245418319551443885918276694002710230953543842302331954314784840078493295069598213511097511634262568286887397941422393887804039489403173197662908499222523297221850477849376699,
  57646047379365567380593801]

private def localReplay429_model : ClippedChartReplay 64 129 20 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay429_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(82317918629/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(101122349249/750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8430783593949/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(317134497207/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5779165303277/10000000000000:ℚ),(7311797901/12500000000:ℚ),(694088995283/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay429_tree : ClippedChartTree 129 20 0 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3108044669688839944544063615960752484594598295002161967189477510709173506399390551538868783768605647890246805283656453076552317935282502360411808272515400358818461642459487960616020423997533744040633919988037915729807139167269072129796552354955520 (-894935963600622051/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106705649040537659486247397701500760168999274705244500818182382822112707097633731040502533116557293812660679894546417183667561079831758317038980315940614853246866379429572410001725853130919611304176842542723218591712355438975360430996923549221120 (-447275202435085533/125000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3108121482089475213019655149389265699775207358977623925997421723019577917780328477590293672836127507925713183226171633286010058155164304499128492998928504451298563387585786649752206915474322969265101867228881596400267005229188559812420742008537347 (-178991621183271171/50000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3082075201884322678933938768101128295295559055064302804736605520650007514069997428660695160106336589570878432207888098829290822493806364472751730788361516589437768016915919524269377264536020232475271415926370187166549993976244962730301088097894660 (-110932282429366863/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3054550029009365238367588914162109541266976063933858615139468415140559171903962776347914198442970880677687528379999624532279425386176946085680709069098377752627823603293986581243314033419995965377252125175463232817552857988702121801587405613854850 (-879532615633452813/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3100705399787406610260559890137231346174391334311022567798712154403677071414530040453698572764227522410243310096695554393127362291559717433551286354708010146644018780650178474353664326824694882142372453325823870234259588970985031304016090641727748 (-8928226786092657/2500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3105439742128613945214463076471387289539382411515186512612635242014454165731707417624546239172027075651918221168353091248509916525237245237158794994220810289091725441820710497179577139457888036813441546898845113729231924314508047277174497421766921 (-447092937860965043571/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3096208813835821623662799278923092369610658773330413339385196915154312803047233414595812248392880307683530392470929429413854595252782430345956093087788675843827617483642581476688414143907846843589561853797699731755906140030708307182209388299051273 (-222881981271893576157/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3065072181831381178600959089764218558574695600348265436284938019018376427612737191505494718240757758158717184434463507270976598170533879853283202130197264471065970793557984269417445625398059971057283381158411958632931988971341392875562003713896578 (-22064059590819913143/6250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3107233698480372554029728215939401138613286960597017241434564498731789430833582034702731746975465868139487088858421616992788184926837017223828839291290064888650881092155729960952235385573784672973402838046960413580922674221179177005856230361530635 (-178940491695743757/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3023488412167294656070221277034848620770236333716697727911591048209577313837423405826253126200599364467795856562386236083874166357517014566854519683359087420939478516699266622852268549691326626334457192442981432389702623412004893407799597448716418 (-108823585253862537/31250000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107767504292042219015308914520180486179360294111868568446661107105629916438415499332663424656737006734112383665732109605845917021082417688653171143845163845604276840289488183242291747323002740495448549259728522069664349022970540890585013135868168 (-447428083699042047/125000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3103301836048003452483111993165828336219801742438256948398179747608265978251751714865863204554740542137756449440916062377549446982643177276532680958470587528992376803764763218363813376970162266855636690345990084048010749761012289046342719891308813 (-223392571483947059/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3031614012880111931427011079803225196861172327115921922887018939757368228814026801724425792007230710526033308503728108685371859793350866905368734776807105817116559422713459745251713589451242359433504854647891307330611662446874438116956068286177409 (-109116050253643969439/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2910164881754148564551251599686979966920785037133164691497400125084868191861864578521534138727858575274080668252796517693283422951711841305590030383216199394994968227056326232621250199625980579909646588107655979616485535497632828146654715969536272 (-177351558324106075167/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486579354395631156473938291011943230054451749860412408499507678193715294775848581938220460144585684264142590925719450616550281116866793523394635469522416166787799585821371648227628825572621570563353467245004825247596494425069843451793590155477265 (-223467749396235067359/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2576884132276085010475404426167347391644903182145553221452826673487036305233850695683524099631420186840265969323872425127913361092818908869857599653293770013414445432405378994191468875130438300771109807978857568224675384846048016959138765088288898 (-1782423814989923487561/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2125342838870612369413231798957835246844509146460243656279203032679286012309640927214963134239599921417025299033063410793225561333856399136089451127491563479755608498696343011105354717961554758376963462793440724361829016140595652536592326336725121 (-356467897227602590833/100000000000000000000:ℚ) true))))

private theorem localReplay429_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay429_model.capPower j) (localReplay429_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay429_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤129) (j : Fin n) :
    Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay429_supportThrough32 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough64 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough96 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough128 : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay429_model.core.support (localReplay429_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_supportThrough129 : ∀ j : Fin 1,((localReplay429_model.core.support (localReplay429_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 1,((localReplay429_model.core.support (localReplay429_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_support_checked : ∀ j,((localReplay429_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay429_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay429_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay429_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay429_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay429_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay429_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay429_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay429_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h129 : j.val<129
  · let offset : Fin 1 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay429_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay429_supportThrough129 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay429_tree_checked : localReplay429_tree.check localReplay429_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed332Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay429_model.core.parameters p X localReplay429_model.core.orders localReplay429_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay429_model.core.signs i (localReplay429_model.core.orders i 0))
    (bank : ∀ j,(localReplay429_model.bank j).eval (chartPoint p X)≤(localReplay429_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay429_model.core.orders localReplay429_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay429_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay429_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay429_model,asRow,Row.eval]
    simp
  exact localReplay429_tree.sound ⟨hCore,localReplay429_cap_checked,bank⟩ ranges localReplay429_tree_checked

theorem exclude300Mixed332Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (332:Fin 409)).1 (representativePattern (332:Fin 409)).2) : False := by
  rw [show representativePattern (332:Fin 409)=(localReplay429_model.core.orders,localReplay429_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay429_model.core.parameters.k:ℝ) (localReplay429_model.core.parameters.A:ℝ)
      (localReplay429_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay429_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay429_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay429_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)+(localReplay429_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay429_model.core.signs i (localReplay429_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed332Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay430_supportWords : Array ℕ := #[948136328975315993331108786743925240781739296475184508228693259220784683230898469214068398477372914220893931067139573538310822082090990560315256505454233648692824459984862481188429650681556415855308981398697247657466482077246274213718437873757615316874676765039430110275866791911909983512333204888057055743312252732818098006403894290187382616527457704925217343848463612994043482598329320856903485981964484147929121,
  877612357792502031587174509404983719547783360380821476956980998863720578705713118617953019534910325465201774117709499025147780248098994410877462660404010039095783582344163848675153185773265097413329586879411213011520945365200389899957841725061275836461302831993418239109970933975904293999010452503960026364708962778130806140641466306946547387207987699379410651756451861587513262516176781461058449735506753660400261,
  424696630117667492083729160849591275211759047133609686994523212019556034235216184348600882616034345470846208464511217038041851361733607971737957908707187873661293726682339027943744986703268891939378359049253317734636297185601581910682238909844315876349475734661037542814432351275517877683927863628198821420739253942063135864149749310863375617647871861823201901575835854478196223486718235931911822593790230682169744,
  927915426648429287678429220968252615395276219369604868804047440412911621733221069931048068280285099140947326161084229125098731642670171371268294624313549324180155019222152985459166929654928072458723447934788566586427718047246994690204625770346748900377020078728061263615205215772011900942039894874759833146750146986467824357873694534331541852427611810127541631520261188509705812790923072484632771614326859672365664,
  754236858917547357592647727784451956531529010063812944580138046534952716445643820792059348283926872659079465303215802515918931150189804578556923365906319780296288338952050901814576898161700608282667461471946218608700711093474848981885987001520323235162936245240477942762448317409200545258658838421825908021452617244715131198333321533035084108628336376704684311391722469674747172583469614466169036158598697700621469,
  791369639334726264611200447265577272223408360424359255887736652954925146843061106744699263042323563793430407520537598378275708988557126386254651953332589149507990350883747857645240917231582420623172933088145586405509736597621593969488835362920677417416409277627442956448018587300190596990102728347659115617180671742816110566584145535046201461492046025727019212507672424064248607553670751769350171025660696180438468,
  1120898016149796964613019749394091231211710883263188332421875423494701223203706929586252981522940807567419142518208277044553127395656391578500709210212570188048545926722553867081565168863662657132557769753745707350846741315546641490831608535187308627361565230423054770800309712439538383099736080855243492318598977731408831977592917506299822697155634064506340850022796776324793779216767695569411371001535892556256864,
  811341284625625150932438558308605850910514879740151998087314160467868087469397414715337038448854333552055600336686938659684889567889856516723780909787895987542358578637167727994903918334152830387865292750939989010448585991734370890793108873797723153611648487281763099816233442831040585984809452073720406621863312967848015213344589297231851101547878173038788823656248249765530062048945152361385754633414686855534353,
  42912203464011513232337492]

private def localReplay430_model : ClippedChartReplay 64 129 27 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(162747173/125000000000:ℚ),(101700433/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9995121289023/10000000000000:ℚ),(5692446843/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay430_tree : ClippedChartTree 129 27 0 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3089956925178643798310183950651422260838748584627829008547792854545229704184105578674266299824286734163858473589900278417145483910703686707399431217600910421468763252817280080809102517406506752784728118548903919755559790039701578692642703586230528 (-889727752003206597/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090166576929308940505994936029651521185307620022401307006066602009845344906968067737502822977643023151258621300696673616275388308548578184379638121289011170344267922739562463255583033155717381373527948720937782395931327891175288287859257952305411 (-889788104615921217/250000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2985700852516959078057139721517465497855443065662208680484708865669456578132319953554651826632736733586136394455034798063970869670548472391302038111577637662334730487062004340002892363475268451325108007235577298838187471702493953648161673968320641 (-859708081199000841/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3089750998139165594664204569401284377565652664773470174896777778206333785101491634591193653093104323863574663277461031669063371683198956541808301726921786774466780911807257545997767423271310362988549730582947030340127731259772047801291222948380801 (-889668469236808149/250000000000000000:ℚ) true)))
  (.order 1))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3088981285270001731180490427989049146128525782790971418116417029686129729068099750676281918487276643117849222944801077607798019277811105282254628765096844234582627887357109106384703574623911505224184174934708086910828228955928083842671419266207872 (-889446842242850259/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3089201459980943774963587736038374685885230733714765851129280620519635168887454347857776350555903998603582213167655453619492215368606321539604684737519329071203160160403079636494572756422492448275190471682461207461584746840175961182508714038264071 (-177902043428813847/50000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2545859866733611203712173619356969042225444206984703746447348387222587993690126470006261821726584525241284522797253654872873695141462717766259995588544538665073609563652552734306463257670090194945068290964294866732978427649362311314251102532010242 (-183264866267516349/62500000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2796774306539634618071553021933581564625214719982675503132320638377467823506238752724288128729413615760979326815695280367702562750449410217541336402075009192117144767688953318286658825165349800392974653915575534154925131985286511011684467019219210 (-201327057415285251/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3088807005252148274016069798600275606740811511205488244118152386841399003678088111893634302428909977706643327644052050541775095727039207635246357630569174672762183345600108906472443028178172795400309581947396359321676722614962627775331160908759306 (-444698313242360040621/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090025454655100315049492791740359692133590756708182319268510947892002810588693866435794885364609836385310020858873392625203805317892296902826281818905646249992745332311274051143036378795528331553721320205307063707690706459921618577179043878256909 (-111218432841913473/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3086632867889990232131361842206171977133592542332559226242707344848751324277872084402296620477935053352220069508253124350477719541238643527624186991357402939869942643148796822672568575388558601022335242224224564744132600656374649562988293775483149 (-444385307832845941467/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3089004310757340123929211744603671488266208621978855176170098587671851614743000897925091108298003981245428338221125374932735762298129348176108198320892611982451199455988967403483285935106186697214219654899964647960153317078185968144567460357341456 (-1423125533838432357/400000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3081840649267259788285406711491758808419502076364615314921529839734474634335888573089966598394224125736588038915494935542369586733075118235089326327082666251361227870033874975155268015547201230069910577561673145119903859870521258192302438606291218 (-221847680063931117083/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3065388469719109595151067672939398559034397740658654440894131892859310671385689453611252846412690654007473327267117173882235012974523603523496127059913380970933343350562848892999611480006973818665018026726091920291837672033139903879490009215926548 (-110331683029421553/31250000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3089752587001979822855792521433086942378799007739984523406374696189646722738027865623651810104770760836364168233125611035279768577557645234124532520616441333059618401536004242139323666570178573625111059573825313888265300968051241215246257154076800 (-889668919640318529/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3053574154678340743991040399082873263627340119512502165111948259591710121617669715698882001010696094212282140595691388306412860185697391332142965728439144766616543046085640000403839551789758442282541012371315122880196502678889034702791106118942999 (-175850326229248731/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2992258558195451217654479895582754768815726724386930249279000826030406549295017182848989516221101862888837438350188657774528282901581653426846223436780044183387046705202685120588717532465687864826177911280605828359423264588514964424673657395466519 (-443590999875346842921/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3022829815507391516067129790484828636293750744434511341132545549668220480676867876736995996211197352299694513760342588918356477149396119603223144678686368506944986140234840028310514008199670050140181862938089730699988831024020399935790297609691414 (-109271473826556500061/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2044121943005938309766927942376650773882388782977268732291285080280772590126140845007017606529489365906937205278198988499953849139621184303209568960767708341420718115459595914280762799540576178181141401617764135012767871845942834649750127191216257 (-889216140594706938537/250000000000000000000:ℚ) true))))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤129) (j : Fin n) :
    Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough64 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough96 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough128 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough129 : ∀ j : Fin 1,((localReplay430_model.core.support (localReplay430_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 1,((localReplay430_model.core.support (localReplay430_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay430_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay430_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay430_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay430_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay430_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay430_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h129 : j.val<129
  · let offset : Fin 1 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay430_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay430_supportThrough129 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed333Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[894341665322824837120696096082436779458775041072736081524238861589918038743320664659348701328460085039310579529423922688061678788907899174560174463026644104498993209341024264640021251494894285229552302633975729192946836871693229380729394019681876317467089347441345238907475709325361581481450089815973302650992455194976370182356352591796216352153974659460928300578430473271667682944663484542956288957966822868429719,
  390690231058149087693639341357120871514577019819177618686107283495852545700180116672680311036670544350152084294697927438603724383889784925713689998240472547723428691440756655273337828442913580064962691156542908286527086115503708991196733960976218529446875187710655989991956810138390509521366183753049574257056315750054370961143626320123834901460077702346846584480704281395812911716128277538937759274094763841224168,
  955490293505414443643049598138024656579821216762983897728061606144898503914614713556355074965868847744472678401001288192006320591552809969855727136110301703527034069781719365472952007132035274120234663245799671944769229757072987431736597229681364122967722594178732511320593189835230162312621975961793524472924623820705716864554526120584389585802057190929634876596273154568845464037235597069824191634399843565710608,
  978491991654727056735890560264341949785388457020846580018845502081835008781932398207306099640653909279674308567273997131697404870263369763581158438939082540754703476338726902677614452216110103694570979516212625120599104521574329840125419128195483936528817560658706488316490242781514342919952506226740620346897919048767301087920331225260163480236385970332701274688541089714569273466155972970613104999319305203669356,
  772737916720606492980523976571081850251142626880329437403160814650366861928151783032929848289828970904153295059426393813439587874129191954013620555716343205408321592682663380465330037337408381001536430205433198681685929468844694708249445718179729906175097299670235513059045916559141406148876932591302782859675547975994500519737077224749567152230589533205336931847888344993548186468403337325558995463896337033406142,
  1052853184655046610476529161269590020326369727626347969624787425550746054942708352060444448613418844083085719138784554061775473464798525832586840185300047467582122122061876292780211344520568468418799502807909676013715027240824178226252996125323304660316779764455454545561118102565026607091240015520023453455900242126265704505368750269524073196768064525796378827967063809927595350450804176418486898178666315194644665,
  1147525318533466575742451273276440664866144474482073373535166952295516366802678101325951775192131617434889645751110230544056096057879389688830194606115613133378821235215506656232119833434658679081186941682694366741442104001335094907437816615510729889634967494156753315592827595807114714386354037297757650708234308491268881556477661037697294534085803072055094692086856919990962889156907126110372662588674349354336579,
  443075866052621983615144451596571280366964160514995055590798919057494661887192234266928600505397881697600340540478548136909302340422913380417536563779467753919915603738122104099067400115965044185852157596079721132798399974123618594130745580500500642875212383732196080401390518769190432]

private def localReplay431_model : ClippedChartReplay 64 123 25 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(82317918629/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(311867116811/400000000000:ℚ),(259973243237/500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(101122349249/750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7431445691297/10000000000000:ℚ),(64476216293/125000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(317134497207/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6124835811957/10000000000000:ℚ),(64476216293/125000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay431_tree : ClippedChartTree 123 25 0 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3107954338930819829713349138300136892832652918058192842957058853610737187342056223738945549618652739226942545773025723330898627154667505693114834184640172416846935889215110792802721578538924032554946149265245023212006147071217482550861747943637248 (-35796398193025839/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3004582559589433127021330609053990542930317257980761526447489387299496545239752821388057631037222262788782222377518169890233937886155446413180192078613631806558881093723490026831753188709857518712108399611355525770931538981627239432422399648448641 (-865144901103537177/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3107741014562830170328632125565471585363137067102951220500049210776402931087940634930870913515165798647670931746552151856378225380985707514885865635063263357205564162624094236973330674837528361893543046260588563981779956822041444500676198353862912 (-223712132298977697/62500000000000000:ℚ) true)))
  (.order 1))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3106814577307562537384536188061183223547502265315323818524570515946498344320873826137788420929025692857761306998970345954038278977955729704173964139130367494701461306312178345147814731400863512046715339854407505161053536686848073309161153799692549 (-1789163542582932076353/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106027595322894270149752355197414330604423610781826314561134576552513190974381977935510238754850794577581345281738612019450208541159991226508482486763483812562200416762956761231387263413871784304370969143466063268294953827567027184458708942123269 (-357742070141907801681/100000000000000000000:ℚ) true))))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2826297513473700354262637962004948234150134940117242893207897445994387605289529849430825818547602797849968531287866307556000990561015312749499931536639839149397441592400325555892088048823732955402486038677480363984125702563798143010524678222512392 (-203452295006591103/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2553372609198025062531142085145876288513536679330331853530861700328014403143202160320310393871931511555032050098428746614296943403127627182013030732228678496388736895564036513103567312647762470030489588479630307905101668112033676901970790923108616 (-735222714469165413/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3105733811983876467647047369748301801895302679385614761534093337351150243942318188769021990171401390380807349607930867987528839361804481231217010470127728424223484448495847094919200771833092514121488797199435540070289962876922008857362568078950664 (-89427058143486543/25000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3107397611819537115860064612631118453564839526701709166340066491055418430236075773175216091942620236842317235753381852183698102391137061429550918544562418420832407868572082607446820757015149955669760422680509699161506645768242650087192659430437133 (-894749646514542723741/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3103465202401608842911473182983485721664597615120660514820034690912735287191554570358230573232109096286988245640412612041305740289465567698433494154467735556041609963949644206395609531490289280157465472139280560127787160046216863243076438087794957 (-27925542419021130963/7812500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3103880650957095065082260023879545057395900935645306832220171007502310982225251488015748608793002340885022149124545013597811373700109605265399327937077576888560095109396223934140049710503731398063677379754684699211469731543262061550572818201051406 (-55858559912417321553/15625000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3095459078963024960497775263206857289054297037972333211895241979887055939976312050324777351083423473028407363428038270012766303911018178992842953152019858160791951863093987736854384744569265235622993129804786837807751085747452695940228072861446417 (-89131205721040093337/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084160623398206110052387665431123621874158938285325332671023795008904427777942695408616252617596762448112472298813405195025305389359169344865726519259636410556284800355244461544517299798068964471307529518908666076092627827404916900671237659820307 (-888058765946109603/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3098098674988915744787377815886425764773768366560538787285786982116049592641559903584011892346541155310296781644033164105231421125890853731060875120969203603715903081908499828215301431095453966105472562443218940567371049194915645233565320740864265 (-17841441796484961/5000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086930870831891119832041971798408755748994907612738625401842771951144565966455703918299206684846371814046460359766152154263045601870627232570191368870395842609201082349554060986199835129483299070080610028521197004752065140323484009785883800461440 (-888856435690440279/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2998819389505708416353745948501075111333884694470999470880947349806083208692545859581575274582051647778148224944888179772716556719778955403422731450127935328200472030495950452031875962168340735269320588710423914701563603341542494536297119605387542 (-891683479211107978023/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3076973806186130231325319438538992188938414082883295439658939157168393561741888621720296830614915512166497040860483074414234879570695585126842524616281187026157099505949865894572795384096613886883366755126633081176366359434297603337419957982314626 (-885989360886642657/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1872884232784749961548275996981003425864452866899737235697594739896652992008883941912512807740153208976183603776540100298700743731119347055927668851855356015593107758042822298185077185139335116332103052274084106358804668004154269273980331275321624 (-111736126562274182589/31250000000000000000:ℚ) true))))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤123) (j : Fin n) :
    Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough64 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough96 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough123 : ∀ j : Fin 27,((localReplay431_model.core.support (localReplay431_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 27,((localReplay431_model.core.support (localReplay431_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay431_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay431_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay431_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay431_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h123 : j.val<123
  · let offset : Fin 27 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay431_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay431_supportThrough123 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed333Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed333Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (333:Fin 409)).1 (representativePattern (333:Fin 409)).2) : False := by
  rw [show representativePattern (333:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed333Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay432_supportWords : Array ℕ := #[335045777709079566833542295858258192736949432621815862629969399313504786693631697670741108455417069420394132862863606914435519486356959015028986521808773725917655180653109818281831894733601639203135504818159089806129879248229598078528927294656020843913197407659456772390231747732201434178964991583636176521427850876889485136713081333392404359448320744577393011754612917614978644352205426531549420084021906513737278,
  350649051139548602018284592990523339225640993894072418130900306868270824670081467508008824986174755901461744794635690229459505090001932071421722106008953302859618740289086045220899659010700102886311830258421030725612758266343854592061720826412224494524406197951288910794416196263986905576378510381466569433485219066718719686520786494996967222427250500229663083824734334620756834591088333002219830099767618972482094,
  621647602558858155158125141531871108775652090777982665005704685988460363568949497381706251265684826748806157635631791786946469545337269798045333941767241104397613401354401724464908150487713424518621550632626435196224427871441662220526747529901110444959805330637160335780997239351619984867737718406610798413273441969329431530500542635385282129928489196265496647424250827244404378184618576014015777937066915779037792,
  236057835320609314684895728422813887455274487762456361483157680398900989695851038065303186614438612612137753675691475630985680355392472359437120445228501897967134700643528093981335119224334495710072919165512063841582950053481180412664245800510645522086287571916162320567569111679314567064927609172549363166484416197914874049089095409372125915840633628097759261201142748506656615195626299726331650366761401732275702,
  112753716512110821868579584612278923179852412021174058767471814712218562024149915148097764250185842856929911227486344328336812703560819606926548520194555883941169128937404626446290382194379901311655533664209665998073810048512526584233048572680396706740083047111894022937291110731359368559336413742495472926145964602712653752419063300708378355993966660719807496242243637121787918044659165601083822093399153313572187,
  698071593903001814757895947855115107464139072608384174093247248163429568045110781271123138764943817389459040435859308531737703022202323121269356877312098963287386981313170454283996759639869361096437842711995746614393443501970235346334115854635537442037834266236487570867682464905404256235617261093520409767072897101471108076505888086356282275513802067769875838464914099453113511027961722160883631410215829901393587,
  474237583968578740449712419144276457115098266005843343344615974617604124447281767011899995706129552508580945848556022589817134112783706464999583533929676635110087399122481665423978041639170176518155515298613503531477831282951709997078264892517493076527931324374887751706317707082618210452060779898907712191680156769107300784426104637097030087947820782557953265738957455496704259455581358267050345296632517461324586,
  91935300172474084020170883861839807241415104037112496815082475589344564204917239740282055922690739855715247326073907973583232630033291686550775705967941998593089678006505439827120031158379197445504959815159391636139715836478099905046377846348024707938528496161965594522625418390801823513154279306776671273816916248208854569564016330783273165717400897047715874047751670244834555369461273490337885851342855503540584,
  427040004838657492992240993250528529553850298114430667825619490775294373106082493987824915097950419769328934141428264796456795610335339125813924643408759975253350097615917003170287410810536695818553311749704459106239721873011001338808459709663758781399423406705103698180636514415846592957441831203391587829346454879503595228998692294536614716047420890138983638315717065437325496895024973391681222350447696923907422,
  147536456999782982421124047653637738570395471945321421461634831290600309219342661741146641201811011403612762983881522835542342187932690481862371918908242961459203159220716035470403140994616501134357203126974884032264760973159284872506473278666877151329522820150555200135143764654649064]

private def localReplay432_model : ClippedChartReplay 64 155 34 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay432_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(162747173/125000000000:ℚ),(101700433/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4995125381419/5000000000000:ℚ),(2640743257/156250000000:ℚ),(101700433/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9995121289023/10000000000000:ℚ),(5692446843/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(385181622357/400000000000:ℚ),(422273837549/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9042998841009/10000000000000:ℚ),(112977996449/375000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406251/10000000000000:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def localReplay432_tree : ClippedChartTree 155 34 0 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090003757561262360771203857913098994706326639415325523813470489645834876592471585083590348636712802906253912381035393865473598113760266385409706372166839983025956217968267678529237533058271253238143315495401725339878296590797549027693590875267202 (-444870626333850357/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090147797091784594467810740784103561761011315692425838036910288794258472902949609399303460115619242683638405914950688199504696106027571148136883780395924357625635000673019320637802771887807099792336203131382534096852252851474504655197141563515010 (-22244567564534363619/6250000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3089770897994738581746809577271972989939260248575339231684698822664803265259512580641156954667830496179844762963088878500140149588762393465006045468269354931288212453357117885198972228436564915796760969716778422509355973530191804122597304670228610 (-177934835123913217803/50000000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 2979183207018927529983528014197651829073145083666546537676475602723691081669078347280675869645744762487259919840956274129144675519440249018110085303786656241544671306590770062767883584141773739077217289354999145034213091342549842998523541957505153 (-85783135583115531/25000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3089117146064071578261894450118833932260780687076378016854189776931668807383736880735650366037912332880094131314612173638207555523336841168276328069997239843591847511436848470423846960337793992606420778093448224240143724219590902795703617916829826 (-889485953956929591/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088715632616872849640674332742404266449275314500282318278838969155306232590865721581262743421316703751498703453868498952917131390721259508924034285156796748324416237584187369978693360538948546510673453618658842254691855498247643903240369332170882 (-177874062819475398123/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2534149088245071852159260715518760988241829650601432161199699480195048051491839149875360473220730500014341643998368409323772924417426995034544808062716523756169847850685931111137032328193283616014393627275913772427495115101434123349117775714201728 (-729687444119168961/250000000000000000:ℚ) true)))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 2788912925898720653636180403583985842506225592739563320491474220241259604488524389653228598349398708773128308278698575942598351694184439719876210732571802321509096102328825026281299458386321243182424948528809291187659848633516058038838299845836930 (-401522299116018921/125000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3083585637388026750446449822889202017371248135811633788903334756603165245413736780988710486638995226367501338511165434231746264965699198390947813369546616744979880850538788646915219394390111867982118071671764717324780438426419995068201656681865346 (-355157269621461723123/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2799488110273022676958779509727838413756674241035791162724612573090865392039471222190155530221166356066874990365402697471456590484024302804645204537980494549569387311535777963393226564854573801744438256801909181061260603615342305838651614830329986 (-403044820575045207/125000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3084482693704700714456532806395079265450798570763209392031299918234909383470772401512598229955671218637412136683188431549848544832824882694096050559245721371869188499827118961149485760794124642727064118861843539255780204899692947245073076970922114 (-177630293925093880089/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761389263745782718284328212208381765280154430545723674897905458691714741917272072364159647340918436512776804900551781273216611364076208987648311280741139127917911708155794489703962874075657319023190724646288464559360260268545195741769087794978946 (-397559693451286293/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3086952437691072446287182770789088125418816907840640385579966309820864642286865756499840995814433836089847633485901501756721947258373678063198619876210718414245430231007989217713065969777779581700375971097674681081503075552374431817594917182050434 (-888862638658191117/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3078949049180282743052618717926942586541130611663164170078541499426684902793595961307593613773294319981133976789182542763977241323609247617449186357470080811133927698690010156234963403378152285745365900047573660381563968472310772566638158670884994 (-221639530037421787617/62500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090335777795543108618109554539337367890092155086160752063465154352753393573859394429483506277602296765832234924317493464470525155919863663337082684522988319025969660095279699551702592638042620208538827438686202236368788909867437799392678115618944 (-889836848076073457/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3068762823632254464560757934759484804353892455941508834267165733036862943099458004698976586680592447853501961914689758544131090203270910327475286367549109571756830870916242474856644624974658225769680831086773710815107732254783036377238474949787926 (-883625095899869457/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3051608861611974991172412283502584752869929071224122602451242199445148086401606413637328363035123235715100188665809809944704352122744804992299349070876246523341087450626182024011280584395187736568212161734432941879182960664044597094271034076299543 (-439342868005786773/125000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3086516724622974060275390036572233239965053556048149399102769875670685586183841130433413376072994149557296285539308426820675170473181614322449080044397002813765972399865765684517131657723624698197798801347163893864619258223328248842026457308213378 (-177747431658923042343/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3075542423119160056438493249326685087348012667316830057988780762980631974991034788813539990692865329670976625240884432344110812157604842538438202583694600009036798083298632361198906025707606402085570007407566136952167967153513735457111098425888898 (-885577225168176723/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3084007858145671709467888179268233062134012701184717808290474223272904688714609405404293369818970950699155996959359003575338621128657212076126176766684733503051972564884776831525698139888298415388597954772320088592714945299970359293556844401656085 (-444007378923318879/125000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3058675602470396002625724296413933922501952517696968183256780888133650356361227592350382360596719778640705687858636303167606670064762787950491250060051097265728274355744273568198881325120989005281827314476863071737200596952224140992913765340938522 (-110090066519140617027/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996302630808198761942398079435872043606215794008195308890384782494166353710947413240501116536093892749589836860223187653580080403402674858843862547404093356720750782752067652181585189297368163462989284211134194826259786616452206291507044604567834 (-7099585481993739/2000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2930490318139066580619135915326440321209920124444125645862520705125041981003441887385678577040209608348537016691852471718740135679051692234552628247239055176001386963512305850710770775084978616569782674997756114705278949034790025203436596713672833 (-875202492145843721787/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2222767192135703307664955800677781736390758873391963662686896057053636862906329616440696887493611445408951492605121281489364401396853008474165385016376015228169066773579151395004987093488718500636175744097020213391255297251126155605065288502870293 (-17641770048221998353/5000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1532628297412060604865347521758425789186517746619754846119777957289852374978730900921256944678650868969152446061785882036023076402975154828479561935361384898140766647138322783673176671791922986042310386163768088840004975547520573501523153157550358 (-881406862134769064067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 650203792346666364954040518081664106291147932083283020504423508853642065247800494192088922911049616723720648194438784029786413070812127999405129014659057366509632183307509729174828475047113720324389799126827400127308235675797636087277238049734934 (-17742796267779916203/5000000000000000000:ℚ) true))))))

private theorem localReplay432_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay432_model.capPower j) (localReplay432_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay432_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤155) (j : Fin n) :
    Fin 155 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay432_supportThrough32 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough64 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough96 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough128 : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay432_model.core.support (localReplay432_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_supportThrough155 : ∀ j : Fin 27,((localReplay432_model.core.support (localReplay432_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 27,((localReplay432_model.core.support (localReplay432_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_support_checked : ∀ j,((localReplay432_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay432_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay432_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay432_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay432_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay432_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay432_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay432_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay432_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h155 : j.val<155
  · let offset : Fin 27 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay432_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay432_supportThrough155 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay432_tree_checked : localReplay432_tree.check localReplay432_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay432_model.core.parameters p X localReplay432_model.core.orders localReplay432_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay432_model.core.signs i (localReplay432_model.core.orders i 0))
    (bank : ∀ j,(localReplay432_model.bank j).eval (chartPoint p X)≤(localReplay432_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay432_model.core.orders localReplay432_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay432_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay432_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay432_model,asRow,Row.eval]
    simp
  exact localReplay432_tree.sound ⟨hCore,localReplay432_cap_checked,bank⟩ ranges localReplay432_tree_checked

theorem exclude300Mixed337Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay432_model.core.orders,localReplay432_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay432_model.core.parameters.k:ℝ) (localReplay432_model.core.parameters.A:ℝ)
      (localReplay432_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay432_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay432_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay432_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)+(localReplay432_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay432_model.core.signs i (localReplay432_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay433_supportWords : Array ℕ := #[862737402349041519798699420281704020146441063648131733064111788408893306675830491480265427480059949560068522983362114445343456499163203405807653990782140426209156823487825304020517203288421716442566504896862495090890708953162728539257406771683956018930339174828445577177318044244444854166748683713314813406651404821932008107694903801962203186718766508537504398848898942511850798617295547351176260904393150553070941,
  282235370604909577831483308208040340562930163840977953417661920062113062932454911796402157272499292305753137691329426517731664672408899945733806022372797125133283719185858776151754982392072327321949585346784758854838045790075964511988721452820983802878527925938462149814537763149273651986387814054625519646482688926975950070461646731031296236826239872193599490791190846395275387278593279370778895571558378118408801,
  304699539197443253291246066369058735111400975867844935453132137915302600993428271527922050667849490833053412530811603482428299447118167721476625245656471747207362386298227170442575377676991604563863178033417779824410766562069531056897257920893269908827914245635473142619583705383888858273545551848239220985864091558321161113848776341988043331205162814418928583120727423683322471624298898900630854009357911054312936,
  772381271085132046375860166167566323253148721351517162894113545364790246613816412075326198269012783187811061455961566892625650805423985701658711360494410454570333683977990760983137487116646597428369837483089856921080837247376996219474386463331649876983822667969067457668958982544039567470500185079494770785248583550024867629039584182599120386791072923715928766608911625308593368104877044116449786153032524370395207,
  113545456552826075554059294574596232949416208436418837335041715014658236569944647722358267063947585589164686432760918450532561994406961946464144938971801772665829665515197121856697205478881077040936166463762704794910950030816647134404905241524066251431183382116390575293819156880353182565987582266501509732993437650999385933007333027702817142547972296724793394478617850716187802379526842054398080928362870613923258,
  221269519428720058401343118909554547938720694139457516292127025616781623805664974538666732845299206919700744008328149819619245363458472527531673847474270826023195684318896644319226453895478805696935832076178728133990836690810624630489222774832507375583826225860648347997789390734256661516986782010718178430639242775988513568246217006127064004080142786118294727125484019086003390968633128865755036645576938855219140,
  400271478225660636885849713824995772403861806318560410189612493694163781756318699862571870304725358563379996349949620578002690810985689920026894936616105995145927401134100242619383904200306956402023659733485669564638033468843704100464430272833724557534116094728721002476045597317195938511374588663936223598789954166204297703547787677208267727217328730412764100046476715400982547535241817059783606155669417754127674,
  909021525667143801544260609797910234321817801714532354116971458594365794593845474359980935582846009123183562441805655798310039726444751733761513751355500744019444899924931169262432500973294885498251605502967617687553959713838920680822792703405662952476208855518662022731053327025735160448343991953593288899948893957556615939640087657411364350756404105123815436340844239941937401327766913823951942618439362840115933,
  443186662361754459147349214199986782932626038459496118820996639194865079893657015933016707009325880277858435527254917081141381315404200572872964290624993824313834127405401180582308114183857938463943582328678161366871783610757075557748774358325449758298516639026208692949170577176005049293037261214282215949202520904902569270453023993630828054875759861192166140241840348527634103308022504735710209865859938557142606,
  181929216854883608628142185537621649857631060901131199243351072966429261355311]

private def localReplay433_model : ClippedChartReplay 64 147 29 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(82317918629/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1926600294037/2000000000000:ℚ),(417932988227/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9048428997449/10000000000000:ℚ),(374039436323/1250000000000:ℚ),(13748744823/312500000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9492958167737/10000000000000:ℚ),(225863046227/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(311867116811/400000000000:ℚ),(259973243237/500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(101122349249/750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7180521164733/10000000000000:ℚ),(1352255457501/2500000000000:ℚ),(317134497207/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7431445691297/10000000000000:ℚ),(64476216293/125000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8714655983463/10000000000000:ℚ),(840877184591/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6124835811957/10000000000000:ℚ),(64476216293/125000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8430783593949/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(127201682783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(311867116811/400000000000:ℚ),(394927687267/1250000000000:ℚ),(694088995283/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130549172857/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(130549172857/2500000000000:ℚ),(130549172857/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(130549172857/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130549172857/2500000000000:ℚ),(130549172857/2500000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(130549172857/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130549172857/2500000000000:ℚ),(130549172857/2500000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(2103315426617/5000000000000:ℚ),(2103315426617/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def localReplay433_tree : ClippedChartTree 147 29 0 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3108023806096805829684967539677057041866182041770106607348688023610017767865476813016882501162585781395529820834589477783545819579674483284041326377721268775576520226845088800233269329394377807699144646247921729117450680045733431274574488289714306 (-111866244592047603/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107591843786826355389265088994136630130258451065034336811527602551163126991858925363377502564302981160778447821334184157697637969882928226578791191185442693409208815558735531371420485104603820522695784093306719379479116895243892068113407087235201 (-894805587269995911/250000000000000000:ℚ) true)))
  (.order 0))
  (.leaf (decodeClippedLeaf 16 3011495154707956309086257329986526913752099182999418429314483157474728306030331270615371955563251219047908454931256509707717261260525012338442247210820079881463496691897507884649350807813313484149333825037459569397054779403151898000904653109502082 (-27097979008574103/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2566527742125361605859586526371386360880102852535999475744664758681867943749247348205438644606923771547079330516134278556466640076811427697958149973880506230185021382727450175680040868140915733422193894306378353077991461632582915845935477578965122 (-184752648786910978191/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3106572236658017243196047546473361692879042303052143287550206091850484958787846627061331705927072462741396220688870591309152315589776740814564973142304138433628973098675945363902634961697283380032455578934382607333711675890418357543075321603764354 (-89451199437424149/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106613547091183523145920438392575507772513550555459870450365313078684392786940301449399854724904349151253439579296859285923487831158210420231097336825157226759900889210989695239880120946308378046155880092260149479818687031375685837304151005511809 (-357809560071241468779/100000000000000000000:ℚ) true))))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 2845028825564395439694609109703203578004056026090733824179561241461768788969992984647671226458826798552358577576581837509008650941923384150473718613665865549043885372576077611186739402328187696758605011571142540998198851918446438986757284395851906 (-204800676770535411/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3100984622891783768225278207782475906067592040764776476129862557956646763474241741127020934620756159492738360879845332983231360426734926560436802063666396698534340768735808163774208937904949998773869277001324666145976338062090354176316355488547083 (-892903079072686959909/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2822255524615463147602315313746280941419483114247229508470185709110083982199397293482929076098726361649286112111503029197809712300050687786853272530376977519453949004614326833268389155527375795264956802574580113728232917690134901278704977755828352 (-32505813436076679/10000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3103494192636233329852275064315949059279293681274680241426381205770132973676304597730938337277848210018567534627284797330150347974635960204172179967512065781800905464757102184814065719426499102359963802974894602523372092983470215194216693100880002 (-44681284711029100257/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2771207498247296071693568554489316954171207332800339485916561962507882112620082791741912927073795168306725592547269780953548421626185934519168289704355574020531914724570819906029049887146147139101409717997707838275859944018646783826871964352499971 (-199486616381850624429/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3103804489729744225093119026419608180540616168836568179293668432383639976196306296328146890427962814065446787397410714722258371429993173270398412118196905320880788948479100139092642774870525904052251969939476805080136409949956470390773210135552130 (-55857189820363377/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095755284666660213747927074176411735502807753971459479072581100863574317430256042777766581967029461664254506650421698561734173174958942541823344278544623873817682396959558571023569164020696668364086913058308076083342005110653469926767268487852162 (-55712332727413296939/15625000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3105084956876308467667437125200667830072359710357257767107877165483059879836827526103748780827505470354952106860819015392487513381674988080955512027400181580430066900951201508773448307473473775629478095379298279251827312857305253366278125266706562 (-13970058186566755967/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102933897095352330064240367710490747082425230795139399295586724548969090897185357785709093365215482334014097693068833493560482115747273021124911405694112223646089718072098146010317132059308569674315675678474654486781734863325999112876769710571796 (-35738575257831561/10000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3102009231031417063135671601242861129078727208214645899322725583946684462415590321046049854998734625295357756696042856614740414798760203993325867439052440822048647320602298910192956659038092072711344344120695854229800375118942589614080502620491906 (-223299531740167884081/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090967103318293472532365120056624054080429110575243034040107066900993334548069845918660137479597047134315491771697395201756613045638017469251058225242492535563357620169514573016741616757671391442795056238009237073208288129888783851841591683096706 (-890018639796106377/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3106371831567991408019045538045582494192492731337815275784853582158202312828833424387079545144507357398823401630637946178599645568270979123023851937725626524780460246020277934799719492656970627920155415780015559670497589347670957318567370486186259 (-894454274510831361/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3085107377259949737305385736005159448034533986674215573294069304343358651310655268224936472531884929634627170902150595010803815490511161274231497411595485654223288548525411523418790245191849190170256170410850784087041784135196099104629835946238082 (-444165685165118782161/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3010594946712586210657546648987131039585885677797574513059381199414261616899998223055386726324202923169650724614294285102690491814306106682837297571167000457612777216315106234216678348469565137582456506130168227678134147295002248413031047699091734 (-111485439090960852831/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2988326669716150439380757195522322272081109711780875622999212890868840422717792276752297750664558721821537668156894716545387626863891342012630603589428917476740749579360427038625514867353015937619501298002539800280457690898154312983133535785107585 (-1748734086815647339179/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2294101115646955832645422474693715611814951664117009172530480185503378749860237611609664244389848581435607287466856516403338361957406503217441814693598681125147379599713982255291027006232046336168804313277878148766050848556636786125154612077920531 (-443088045414103796349/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1666563207422797398233639628751441947714907485467170866775363350872997888535739684143320324243516057130715434109666646112677202816597533290865842273550622130236943570823633372668895140482222532423615641711689228792571407533690718102180280119660820 (-1771885039443840720009/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 621511925321406370281019761960023106548743502475945512849595241711800891990869934116511010775703090771389888803125142922352780716844363999474399747915909546461891644931035187146563823202905076989019634760766489221711025220951442376961097599389972 (-891092970486285124671/250000000000000000000:ℚ) true))))))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤147) (j : Fin n) :
    Fin 147 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough64 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough96 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough128 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough147 : ∀ j : Fin 19,((localReplay433_model.core.support (localReplay433_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 19,((localReplay433_model.core.support (localReplay433_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay433_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay433_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay433_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay433_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay433_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay433_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay433_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay433_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h147 : j.val<147
  · let offset : Fin 19 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay433_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay433_supportThrough147 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed337Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed337Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (337:Fin 409)).1 (representativePattern (337:Fin 409)).2) : False := by
  rw [show representativePattern (337:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed337Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (3:ℝ) ≤ p) (hb : p ≤ (151/50:ℝ)) (j : Fin 4)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![329,332,333,337] : Fin 4 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed329Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    exact exclude300Mixed329Ordinary301d100To151d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed332Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    exact exclude300Mixed332Ordinary301d100To151d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed333Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    exact exclude300Mixed333Ordinary301d100To151d50Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed337Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    exact exclude300Mixed337Ordinary301d100To151d50Projection lo0.le hb ordinary P state.negative chart

#print axioms solution
