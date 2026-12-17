-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_379_383_3d1_61d20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T12:36:18.823077+00:00
-- url     : https://prove2.me/submissions/103db8cc-00af-4ceb-a96b-23eeee0950a4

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase370

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase370

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay91_supportWords : Array ℕ := #[214471087928091180503331818372039232524351645681536726222459349398447758922771811513454295146942229301007792063646761943803469481011510276281275585587970281582729147238424015040009712303791717139983965765093105939968443803134985266735285743256854569753514879550266321479877776815483206508282023343323540848905050247645875325583594698026638489479043942524160592401153077059554441702213784929847628887893482086191807,
  847908641428671077969940373634768314960611811508117164630494165097795543426970166010722090268645888686229119648991879602049505542388280949304558306279849732826059066478185196704729270102727136119255474474684495723199456003937354564125684738231368409382670726584866446490306476770139596366675103558518728978919504114832683491504437350990977998018525341226138965281699225782588506606756212626347515222052054333575988,
  58132211511937871473087832672006789102311611157902426232228808051567976789914256982033277173355586386813151869007906145594612052257686627973832442165617663991464543271508368490887374446634303420773291973691075933953486726083745398444413065561001120576829362646841522130990261383970130]

private def localReplay91_model : ClippedChartReplay 64 43 14 1 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay91_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10103100051557/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ)]

private def localReplay91_tree : ClippedChartTree 43 14 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3089944474745444657052148319210124938820814472419827810977519983052783096205196084565179007363733808836655748397315346392342046583951938984120411080860880376377548488574970422667722769707420000641120902829466425263155870064778678765836255239164160 (-71177935374959687949/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3086580539604851403762538193235578966507361879412592786893028059652894954438906724741998604979950259189320440915734885243545580861259771900332522665388227462915524777980660292040664114475311311664508460917829164466918641154945393316266573728858368 (-1777511108810567526531/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3049902318761922790552799247759060338060197707328786788846713460810504529933996554316097481574297208236066489986895346703711144936770379198314127277490796341600789731941288858372837616151357785958807969343692751718203047492294326053433819819540736 (-878194360463928243/250000000000000000:ℚ) true)))
  (.order 2))
  (.leaf (decodeClippedLeaf 16 2993711221605358843921672869515918231682122065470323800609382847162813350272411015666326424445327327065747313228682226154024965348678724132800716504630570075665197076848804118815761244774227836333217089338850406450702135725216192326173500743766144 (-43100729990965899/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2763879011775453709611041390887991341769062073860809876559641140790088432415283640886109604933824274391235310770564611288856471560115693850140683720956444966591928938556986918283531181064185817063344712623115120961705925028378503711409734431441160 (-1591672574487792862311/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2951379331978220076068409812393361502631834919926831647743804206875259920986628092225440532833182543016914695631469518363806063745492630781585735193021079809012314828899336821527711286339438159555519102650669440942472486108851559867715449497268354 (-849825462240671061/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3087094940452643609540648880638196293817974820482628813021361252092572336985618216442026251456495376725220350827285572557382846067040246007186990639728980183986517390937083462356807309193953515393488819714578607143374504824501763761569243727790337 (-888903652171314747/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082275294411172232649560821387776311384221044056233104113243175241297997638052498172188772042561872450178736500562786364908230211286183318063900634209025557880248408065522548993848087536908052337656135704634518607076040007631509551361923624620289 (-355006349935548348921/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3056945226678132190691379204152462569899217708524316149806896934446406279234914053094809546723483204010376454655340467406857976455143841343240053843874471105859406523807717614956325180145918301230153012951760432114464975252559433074572791024320781 (-176044461946726189383/50000000000000000000:ℚ) true))

private theorem localReplay91_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay91_model.capPower j) (localReplay91_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay91_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤43) (j : Fin n) :
    Fin 43 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay91_supportThrough32 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough43 : ∀ j : Fin 11,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 11,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h43 : j.val<43
  · let offset : Fin 11 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay91_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay91_supportThrough43 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay91_tree_checked : localReplay91_tree.check localReplay91_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed379Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay91_model.core.orders,localReplay91_model.core.signs) by decide +kernel] at ordered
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
  apply numeric300Mixed379Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase379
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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay427_supportWords : Array ℕ := #[900808241622950153142452973066408771910729199829982364101135721212474997139842474311134474859774513749186769777689226997282735788335720687638788988359999167270835845546384725113365175866119075186239232071453975990173748574300237345743229819761280988408935596230746422672229171880751540098629822995991615045270861838810659096131575638400680512407647048033789966524222382638228514669120024440485836186012027192773385,
  162973979244991061292436192252452677712199856234338352094096618576891212438561192710446998070480726154419005694250437309799878953462374454341505102481916827178891441995123412872943427753846618313796132864987601550706546088428152320134053024914158977975169471275679259975529211686902405022846182291763310132818007158656859248194900113902726332377031879838359785092345921827249143835849947911909204494601151877546908,
  816024044586747506478619824716980042383995356184257914917338762753380876394250859635405655768607886666458114821133195979495287277911091851992443442272980834823341067795328878947105517959932175695261602494926527623412578915610295535728248810166304925692058438830368751717139837174986213640252196952273213502322086906766902123553208453815387575599715438240538496398978588827166821831527313411767181384116305188045540,
  45610815892110239777564593920068216411994655241216615009636420893675471081424]

private def localReplay427_model : ClippedChartReplay 64 51 11 1 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay427_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(82317918629/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10101355319591/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay427_tree : ClippedChartTree 51 11 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3106995968137681447367695361494600226850051345452655388653204387574505519064471991594329913749832828323644655929870888015145175533143172086624701942923855353913242056398181734423187471814605037952794933587235281997311239309306924824233507086278912 (-89463399497323531287/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102098858522290561109136912767051167331579361587861786282129320722100098850120479416198138652502715687797262499590732519743528340165571807584336918030107226442016203820823132165548743207060581463911041720946920853391956138280185265621136621699328 (-893223932194649289/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3060067967234161838153144163870902033102044858335038577055951608260734866518210903042198125921256270773264143757363225559121217415721695126515370392746014711423208528125852340059606621451445264639286942784627458455256545969615457978841406142152960 (-176224292643581727/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3014059527196027212175974035370983986669396373050635904071601734792792682948537723657113605188384605020162496518225507025879306538597789300372215003444995953194665673459868733207396323804981189821786329211031114790867214425952857926953903747154048 (-867873721276341993/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2779374461487142102249940632219925008858143022098313634550518870949131884057010765808665921302376933076415288702591331490256492472460084758391711500939263926796704649272872602465233027603292496631915716201779088979520940826018481197197580715839618 (-200074519985462408649/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2971132387046096944174187114246272463624847971386427837677413505167580416014602096963822608187314681413583612761487925284784142572523541339290609807856417337822827543059682311979823927884155712110476650179704472338064063752756895869491086286065794 (-1711026401329323/500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3103147560073448998828359261386608626733869827849202062459794669214811966230617465610761343791558491524594390564198731745286997845772733236394090573300735793048881401171411682381370862705752315822041109328296481523050716353585075881733947086864641 (-446762939623327923/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3020884161827284694723754748247038688497386350416250753324689066578187814637193090071426623296669323944290478601205632246203677741241165619989452105783851952775184924110364448133017080377727519613224755001489325458277423948106122432057142469152896 (-869838813552015261/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3099550504897018467652665433801226413499977053249268380199603209601873743900216211731175521161224629807589338207307747224285908671012647594536492505568549561770858269708963996637838312539291859706247334228208244568606153427749967735807544983195905 (-356996058946775564457/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3071853031570992288401274252255893607970193314410410902669686138889050605564692101037265853942393261974040738811426417165184988334061755691303484846693143612636450144612402739848035948726598194563029017874155228062190044046770488995433607618101511 (-22112872171469907/6250000000000000:ℚ) true))

private theorem localReplay427_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay427_model.capPower j) (localReplay427_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay427_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤51) (j : Fin n) :
    Fin 51 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay427_supportThrough32 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough51 : ∀ j : Fin 19,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 19,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h51 : j.val<51
  · let offset : Fin 19 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay427_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay427_supportThrough51 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay427_tree_checked : localReplay427_tree.check localReplay427_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed379Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay427_model.core.orders,localReplay427_model.core.signs) by decide +kernel] at ordered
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
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(301/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(151/50 : ℝ))≤(((10425690362057/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(151/50 : ℝ)=(31050/818269 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10425690362057/10000000000000:ℚ)) (p:=(31050/818269:ℚ)) ⟨3, 2, 1⟩ ⟨10425690362057, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay427_model.core.signs i (localReplay427_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(151/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay427_supportWords : Array ℕ := #[316925200860167943167030093590574317770099454844646138913259825909270822667989637200513121925728823684334448214602881103630777169678250179334909500400719425460332982134554854240685464808407949990459233537495853786739696969110663207150054489699853685831176484253719897679032358857096713572295480685617372925780490461977438108633461937594912090899124872521159312386112364804553369936217592061051601200116276429292819,
  1062374571435053794811677283910121573398471958503962196027004648011250171748411313742989306109448539053639992192206144488499434149108477213580064278669105606498924414708562885736580944751538100228026633132624748302653202182463390405791992366098890695466455427037089403231864484255833848480844083600604560142383580733231890296774213882786402641748826583373250664883346167591716405775896493292753373173436078155132326,
  345433089345986978268141022974761768746362336521145763973749167563048297680751386553897777513044551405951809522832111788526596317374790631078854259647311467488019614609564069101352281404990657983641382530559033064632427511318009097219114066255907558155186177832395684086657366733729811815337126655199400701350320042151095723731918108876873544056147577598882425446444553890687958062757503738325842926727511362434606,
  25954996772466235560826837]

private def localReplay427_model : ClippedChartReplay 64 49 11 1 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay427_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(82317918629/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10101355319591/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay427_tree : ClippedChartTree 49 11 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3107064471567206750835057705952239437849459851746585349053325137858420520795642920725874548501391206136366918053910607804038408102998411236602125743293330461610441131251791266599741885075382387283097411716068973822290553986563005697220393740939394 (-89465373682237882623/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102376857420892638136003739694301510232156105799843780385314533106901404132138038404301800767581432627606477459524022557363091267952355469787988101045111235437095748371515900741160228989626732899708788904988693581048464094921414009404158626132098 (-893303974306920759/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2576842457185879760260812461742510012160174221987784289232563665741708023476776205622387931361726151845956208069273671410163016332035505507384106765306221875176196803652231927419330977822193069809762096477195065631662585738772270232140038713217154 (-185495158964911789257/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3058426359384035701579345176654140154818849225602446925816771177661056557866886315910238078497300661056889755521865777266902219654929894571734351988357564803721419249166843540652539555882641642493197375065132576278898193463781112482288159379808386 (-176129753864005617/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033628873256890836401393312475220290143881299837923375557673833758390213856715667432691818727016597931962465071058592986104987678282711667750440316246937226069220072234840389480246226877330436283344414394794740201506539353966674744843753767927936 (-873508548768368637/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2839783754992719719283041266457561543816859780178891731427397312076639149166667262888834173556368553893862393321688042919227224367075510438724752751390261403626486003006223909399948346677481189581190134557153202519021712215820511932753139889270912 (-1635384859512281964867/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2935551341093622502412082997050500866830923282920661728256456240191008310883143355387136628392643899697638577536416292426732826102022958012234833753719295716121854011502919222906000674670409995517478880468992035232194223374528185515921762248138880 (-21131698059162519/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3104515935613415686990951574909002796511866676823697170648634593553866459427263798944778251635677947698829978593332602997527334347274894676269631404329662839094402403445713960311295475144186785702836901146186227694520953697621676474445659932618882 (-893919881075339511/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3004076024914916918847781747756359889370052586103301175221187983275477507423433524266026834256427962202300654032530299036365704478686110465625787016108931602196626973899378509548579431655190444480976816842569185016855122283445471310110446367244418 (-864999047077622751/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956147509283288316646017218944366756885900301619865350175423284616495626707569290737430284941302771187461245561065593406240266950099484243008086958897075782002088477764169005901504360640787696723846784466024512672493220358476419056480851152171136 (-212799607780100787/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3097067164412466325347478063177313282261530263464073910089497148921141439232453535180034523652412810582157601731156749027240881018397010324882621728597354454492649704849954515798061692574186532261920803968159859509335371434025137226360740892045442 (-891775090200085011/250000000000000000:ℚ) true))

private theorem localReplay427_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay427_model.capPower j) (localReplay427_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay427_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤49) (j : Fin n) :
    Fin 49 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay427_supportThrough32 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough49 : ∀ j : Fin 17,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h49 : j.val<49
  · let offset : Fin 17 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay427_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay427_supportThrough49 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay427_tree_checked : localReplay427_tree.check localReplay427_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed383Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay427_model.core.orders,localReplay427_model.core.signs) by decide +kernel] at ordered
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
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(301/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(151/50 : ℝ))≤(((10425690362057/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(151/50 : ℝ)=(31050/818269 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10425690362057/10000000000000:ℚ)) (p:=(31050/818269:ℚ)) ⟨3, 2, 1⟩ ⟨10425690362057, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay427_model.core.signs i (localReplay427_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(151/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay428_anchorFacts :
    (22001/20000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    scalarEnvelope (151/50 : ℝ) (416757/500000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/(151/50 : ℝ))≤1 := by
  let v0 : ℝ := (151/50 : ℝ)
  have h0 : (⟨(151/50:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (151/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86937/100000 : ℝ)
  have h8 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v10 : ℝ := (13063/100000 : ℝ)
  have h10 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v12 : ℝ := (113063/100000 : ℝ)
  have h12 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (416757/500000 : ℝ)
  have h16 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3276182197691/5000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(21401767367/10000000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(81116758383201/10000000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5769749448919/10000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13276182197691/5000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(21401767367/5000000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16231912383587/2000000000000:ℚ), (10144945239743/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15769749448919/10000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7884874724459/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2763513043147/2000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13276182197691/5000000000000:ℚ) (13817565215735,13817565215738)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13817565215735,13817565215738)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(80013975761/40000000000:ℚ), (10001746970127/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16231912383587/2000000000000:ℚ) (20003493940250,20003493940253)) (right:=powerIntervalFromScaled (10144945239743/1250000000000:ℚ) (20003493940251,20003493940254)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9243279636481/10000000000000:ℚ), (1848655927297/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7884874724459/10000000000000:ℚ) (9243279636481,9243279636484)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9243279636485)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14476858714201/10000000000000:ℚ), (452401834819/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14387560751037/10000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2033375976493/1250000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2711167968657/5000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3924234011313/10000000000000:ℚ), (3924234011317/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(172598165181/312500000000:ℚ), (5523141285799/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(151344072703/2000000000000:ℚ), (756720363519/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6075765988683/10000000000000:ℚ), (6075765988687/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1100056231461/1000000000000:ℚ), (1375070289329/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(151344072703/1000000000000:ℚ), (756720363519/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1375062110343/1250000000000:ℚ), (11000496882803/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1100056231461/1000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11000496882803/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(44961127347/31250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86937/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using ((by norm_num : (22001/20000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11000496882803/10000000000000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay428_rateCell0 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86937/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) := by
  have hpI : (⟨(151/50:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86937/100000 : ℝ)
  have h6 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v8 : ℝ := (13063/100000 : ℝ)
  have h8 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v10 : ℝ := (113063/100000 : ℝ)
  have h10 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/303:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (416757/500000 : ℝ)
  have h14 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/151 : ℝ)
  have h18 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/151:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45753:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(6543198389003/10000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(2621320243/1250000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(81116758383201/10000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2879626010211/5000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(26543198389003/10000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(2621320243/625000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(81158699507089/10000000000000:ℚ), (81723773591317/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7879626010211/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6900627263983/5000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26543198389003/10000000000000:ℚ) (13801254527966,13815985599166)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13802827252304,13817565215738)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957704462021/10000000000000:ℚ), (400988685783/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81158699507089/10000000000000:ℚ) (19957704462021,20003423556086)) (right:=powerIntervalFromScaled (81723773591317/10000000000000:ℚ) (20003458357562,20049434289150)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1848248355629/2000000000000:ℚ), (902898477/976562500:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7879626010211/10000000000000:ℚ) (9241241778145,9243648743460)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9245680404480)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14443720113069/10000000000000:ℚ), (14527254930719/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(7185148774113/5000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(324949790339/200000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5415829838983/10000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(391952544057/1000000000000:ℚ), (3928871774903/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5472745069281/10000000000000:ℚ), (5556279886931/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(73664023/976562500:ℚ), (151751644371/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1399864675791/10000000000000:ℚ), (-139986467579/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86937, 50000, -1⟩ ⟨86937, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-458621173001/5000000000000:ℚ), (-183191845829/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2779244308387/10000000000000:ℚ), (-2766196872017/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1047064587943/10000000000000:ℚ), (-1041789285061/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9761884406687/10000000000000:ℚ), (976533705169/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨26543198389003, 20000000000000, 1⟩ ⟨5310472879077, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10812401639633/10000000000000:ℚ), (-2700918422937/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20353863794837/10000000000000:ℚ), (-5088465948709/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13063, 12500, -3⟩ ⟨13063, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-21780432901/5000000000000:ℚ), (-853663923/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-21780432901/2500000000000:ℚ), (-853663923/100000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(28112926184737/5000000000000:ℚ), (56616934100123/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(5613873063787/1000000000000:ℚ), (56531567707823/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(169538966526367/10000000000000:ℚ), (10705665634669/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10372683435679/5000000000000:ℚ), (5276410637277/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(20938213980191/10000000000000:ℚ), (4201519705947/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨81158699507089, 80000000000000, 3⟩ ⟨81723773591317, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-262231658377/10000000000000:ℚ), (167428568917/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(21715155881/1250000000000:ℚ), (91224597467/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(68090484737/10000000000000:ℚ), (71681949233/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(1863209323/500000000000:ℚ), (19914248639/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6071128225097/10000000000000:ℚ), (608047455943/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753793537077/2000000000000:ℚ), (441663020123/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10541442033371/10000000000000:ℚ), (219596604171/200000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4621878227399/5000000000000:ℚ), (2424692485173/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4640510320629/5000000000000:ℚ), (973859843797/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2995093859333/10000000000000:ℚ), (192951538637/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30062667246717/10000000000000:ℚ), (8128792364573/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1821047802917/10000000000000:ℚ), (-455261950729/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨416757, 250000, -1⟩ ⟨416757, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-210139791147/2000000000000:ℚ), (-524393661911/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(101/50:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1727401105567/2500000000000:ℚ), (216318706439/312500000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2020157956579/10000000000000:ℚ), (-15691324711/78125000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2383046508837/10000000000000:ℚ), (-2376387605351/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7879626010211, 5000000000000, -1⟩ ⟨7884874724461, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(89057412193/2500000000000:ℚ), (374556945829/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(384634344669/2500000000000:ℚ), (1539276347821/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(28449902609/5000000000000:ℚ), (14392850981/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(28449902609/2500000000000:ℚ), (14392850981/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(4759938030549/10000000000000:ℚ), (633291543597/1250000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (416757/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14527254930719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(902898477/976562500 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30062667246717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(633291543597/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(416757/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14527254930719/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (902898477/976562500 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (633291543597/1250000000000 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary151d50To303d100 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    1<affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p ∧ affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (151/50 : ℝ) (303/100 : ℝ),
      0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86937/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86937/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86937/100000 : ℝ) := by
    intro x hx
    exact localReplay428_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay428_anchorFacts.1 localReplay428_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(151/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))).trans localReplay428_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP303D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234115639330, 10234115639333), (10470012347523, 10470012347526), (10707676379942, 10707676379945),
  (10947094302356, 10947094302359), (11188252979456, 11188252979459), (11431139563951, 11431139563954), (11675741486211, 11675741486214),
  (11922046444427, 11922046444430), (12170042395250, 12170042395253), (12419717544884, 12419717544887), (12671060340599, 12671060340602),
  (12924059462646, 12924059462649), (13178703816542, 13178703816545), (13434982525712, 13434982525715), (13692884924459, 13692884924462),
  (13952400551254, 13952400551257), (14213519142309, 14213519142312), (14476230625443, 14476230625446), (14740525114203, 14740525114206),
  (15006392902232, 15006392902235), (15273824457884, 15273824457887), (15542810419047, 15542810419050), (15813341588191, 15813341588194),
  (16085408927609, 16085408927612), (16359003554850, 16359003554853), (16634116738332, 16634116738335), (16910739893125, 16910739893128),
  (17188864576905, 17188864576908), (17468482486049, 17468482486052), (17749585451891, 17749585451894), (18032165437109, 18032165437112),
  (18316214532251, 18316214532254), (18601724952385, 18601724952388), (18888689033873, 18888689033876), (19177099231258, 19177099231261),
  (19466948114265, 19466948114268), (19758228364904, 19758228364907), (20050932774676, 20050932774679), (20345054241875, 20345054241878),
  (20640585768982, 20640585768985), (20937520460147, 20937520460150), (21235851518753, 21235851518756), (21535572245067, 21535572245070),
  (21836676033961, 21836676033964), (22139156372713, 22139156372716), (22443006838875, 22443006838878), (22748221098209, 22748221098212),
  (23054792902692, 23054792902695), (23362716088583, 23362716088586), (23671984574543, 23671984574546), (23982592359826, 23982592359829),
  (24294533522512, 24294533522515), (24607802217801, 24607802217804), (24922392676360, 24922392676363), (25238299202709, 25238299202712),
  (25555516173669, 25555516173672), (25874038036845, 25874038036848), (26193859309154, 26193859309157), (26514974575400, 26514974575403),
  (26837378486888, 26837378486891), (27161065760074, 27161065760077), (27486031175257, 27486031175260), (27812269575307, 27812269575310),
  (28139775864425, 28139775864428)
]

def supportGrid310SharedP303D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP303D100N64[i.val]!⟩

theorem supportGridValid310SharedP303D100N64 : supportGrid310SharedP303D100N64.Valid (303/203:ℚ) (303/203:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay430_supportWords : Array ℕ := #[855406802162221277499390327623519562889516117368908675328805966013109359037573804019472135111503276915619991420793890215827951684274419948400407579138582865109568444786590781333122218544553865605595871201565288856695982914999450823964970825926176764715201513082531898205600378652566018648408219691748028665421808940746843916410070232718083209832037301976870488763471445317140409722465034983193060453752256936017411,
  706943558712621113106261281551203292572095891756963482275445917820577703999674024729452976899549147893442870653737491417870941529315261129318373528863422025049743008076429778878392104929883084088932163028690865343516662669506767152556889425176981870647450453551507547961889957729994126565283459915389667276586041464273876036227611296129961798478786484533212642557267220342112614269361100424919577215224855416305954,
  21282908293763657674001948504567865898104446750548468535855616304085506592570222941929438195617142602761436357645852624930414870151046931568777314248242460]

private def localReplay430_model : ClippedChartReplay 64 38 10 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(672315176979/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay430_tree : ClippedChartTree 38 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3125698654650791829472703091773707075251938161323678059671491371663391473648374146136768545236150300430644365809048836821501796728122021222410834753247528365332434822835879402199770121818838524586952381863318068653718050964465007106313420657516800 (-900019304996270058753/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3025326752490122144493164520678899855566957710010004819729465459079052048447646345833668210869260167118270063343077435337077551475452591913357736269489481261828243290960264298229920158206805059284578757610644526791365670892444611929020312848605312 (-174223604876383671/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2794796042101442331977748927321979751229458316503624408783890902533440513484344291343829884928443723364498886193347275035121459350771566502441044439894589452282490571612513273857623981255598954197165320193270317416501326258972920358362483380760836 (-321895433771483752809/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2988383608308143650045365396466161914226471545783525157760067793738162875573682105655860102782473181968420372264058995847995282913130018035494449191524974484066544455547743289094882093420204972962036368814499344470280994582179854823742330875469954 (-344192214583774737/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3119130660434405112549627224606520462125724437134524676646585650459850244295930264400757097720069219055377355536440867623471520743338138210538788686120716618716937578414356755778677932244098648721141039303695836509548422942635212012495894704324865 (-35925123182196213/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3116674538993144255288863902389151283622195577331508206195705736903235023181784611815922108423801969202211885713808594153164744554307402767607757549161104725661366831013033587656633041570258640200953550999331776569612133637380074915385768001556737 (-1794841740898374168291/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3086757268034253540338524788084758399073740630958863289632493907296478765338614436128684240813442782674526261025364126102458396958266594465987881514457797969276767977771947038714647482490231734276402174857437578120214587531858815585036515417293061 (-888806447013471346497/250000000000000000000:ℚ) true))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough38 : ∀ j : Fin 6,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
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
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary151d50To303d100ProjectionSupport16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed379Ordinary151d50To303d100Projection {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary151d50To303d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay430_supportWords : Array ℕ := #[296766920330655020282393263841609654298989846952801415752832363051846271520324937358648096769228095589104360615435956494935562265016030389649174140842463802232701598912467383942230497279106665465631114734229098286981870184365517386530091674215874920308264382969684420208329041913834532579103147864411321855248983591131742831045736534710363524046503577155469813996085878189711834014947220868372638453175888036573271,
  511827096736485907250145208235761394205726933713832419102121370587385487078920796214158769814399532295627103375583269383347551348289989807841385009478497552228196617844007070588593920987050559426778815825463641985270872921812188344890725429262554805588732209852275637746081764565525798059565150293760097099583582754033289944870055615998369395790383007164772995546185180296747966275821929590300038290786059372485040,
  11061860745702954289855661911329767390771013980808245782652865655779617551311300415411431461766961721932]

private def localReplay430_model : ClippedChartReplay 64 36 10 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(672315176979/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(2074547654819/5000000000000:ℚ),(388992566139/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay430_tree : ClippedChartTree 36 10 1 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3125806124289659073186592533009692808715908838323623240530136906007642809483503233314441109880637928501250669346498450776371458510666354432648662673476317727106263917175232024798675851427457360104657284739609830847336502421765127790936395837919362 (-450025133218868631813/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3050224102552171834800293241569594315929402343873775154962118842627934527425558308749939032099066672764427976800835458170251090650524109051890814941048607846209896965631752421952855317837937263507923820998037152327066891626840901469620462968914048 (-87828700125211329/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2855138915932003931553058070865870040919724968036783965272013166746188982373318345741671160248939070078070886189116819033450391120284813590485091030148756936379534699660171726323149674017387954339552985264127385602156055424984338877620145460215936 (-328845530691479121/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2950895275805483140633590247733225854845306175302518172110213608024836872352505035566945362285069702077967358441454590699298404093777402909192096205869243225462298365767028394186647502113679108128405530278926525617155596811197202466390467797663872 (-339874435006010997/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3123321012613774138690006944845868126280164506576594196553629886836606609892895458179600166796654484441041101325554202674210951665463228597214427734714008051820676261466985871414991010299620603203032564574585319167353320056616287892237650062794882 (-359733864520132407/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2971335188453809701058812608344956743977315317527426820340059446024142670502810151899362389556188144954840407652155238874203015189874271508224960924109072446031766551186200370286096201125142153730377790952346866608292511978723773846250396108779648 (-85557162609911577/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3119287072257332712015392582001662893775279676028283357032601335263365239674607722249773232635246079902369803002173420168041577683044556433426538850015957347465966667098798569447074376084524514579104436600882477941937863709174237904145908145279106 (-359269245448043649/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3120387372779551772781970858747419467257600150094976699274361376669103243658558089298675225077163387473348451117302206157483658215864205634714695059054355654330199159520828053014240380153297120278914717042892764221824817321392339028918843281383554 (-179697992409934377/50000000000000000:ℚ) true))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤36) (j : Fin n) :
    Fin 36 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough36 : ∀ j : Fin 4,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 4,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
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
  by_cases h36 : j.val<36
  · let offset : Fin 4 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough36 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary151d50To303d100ProjectionSupport16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed383Ordinary151d50To303d100Projection {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary151d50To303d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay431_anchorFacts :
    (110347/100000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    scalarEnvelope (303/100 : ℝ) (829489/1000000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/(303/100 : ℝ))≤1 := by
  let v0 : ℝ := (303/100 : ℝ)
  have h0 : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (303/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86651/100000 : ℝ)
  have h8 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v10 : ℝ := (13349/100000 : ℝ)
  have h10 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v12 : ℝ := (113349/100000 : ℝ)
  have h12 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (829489/1000000 : ℝ)
  have h16 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6478193926573/10000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(11196432481/5000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1418849139177/2500000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26478193926573/10000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(11196432481/2500000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(40862877893249/5000000000000:ℚ), (81725755786507/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3918849139177/2500000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3918849139177/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13790090459787/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26478193926573/10000000000000:ℚ) (13790090459787,13790090459790)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13790090459788,13790090459791)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000904620437/2500000000000:ℚ), (2500452310219/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40862877893249/5000000000000:ℚ) (20003618481748,20003618481751)) (right:=powerIntervalFromScaled (81725755786507/10000000000000:ℚ) (20003618481749,20003618481752)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(1845477361181/2000000000000:ℚ), (9227386805909/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3918849139177/5000000000000:ℚ) (9227386805905,9227386805908)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9227386805909)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14505792068641/10000000000000:ℚ), (14505792068649/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8144294283969/5000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2714764761323/5000000000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3937268967507/10000000000000:ℚ), (3937268967511/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5494207931351/10000000000000:ℚ), (5494207931359/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(772613194091/10000000000000:ℚ), (154522638819/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6062731032489/10000000000000:ℚ), (6062731032493/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5517384041733/5000000000000:ℚ), (11034768083491/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(772613194091/5000000000000:ℚ), (154522638819/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11034693770647/10000000000000:ℚ), (2206938754141/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5517384041733/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2206938754141/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14370297548229/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86651/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using ((by norm_num : (110347/100000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2206938754141/2000000000000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay431_rateCell0 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86651/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) := by
  have hpI : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86651/100000 : ℝ)
  have h6 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v8 : ℝ := (13349/100000 : ℝ)
  have h8 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v10 : ℝ := (113349/100000 : ℝ)
  have h10 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/76:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (829489/1000000 : ℝ)
  have h14 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/303 : ℝ)
  have h18 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/303:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23028:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3234459255671/5000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(21946443357/10000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(40840485028287/5000000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(1132959314673/2000000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13234459255671/5000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(21946443357/5000000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(10215607867911/1250000000000:ℚ), (82293891862417/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(3132959314673/2000000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3916199143341/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13773932789901/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13234459255671/5000000000000:ℚ) (13773932789901,13788495974715)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13775520351128,13790090459791)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4989494200143/2500000000000:ℚ), (5012351595609/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10215607867911/1250000000000:ℚ) (19957976800572,20003546357091)) (right:=powerIntervalFromScaled (82293891862417/10000000000000:ℚ) (20003581669872,20049406382436)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9225327024433/10000000000000:ℚ), (9229827809083/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3916199143341/5000000000000:ℚ) (9225327024433,9227774259353)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9229827809083)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7236347309963/5000000000000:ℚ), (7278025342601/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14353168428809/10000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1626917288237/1000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(84735275429/156250000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(786515163663/2000000000000:ℚ), (788377525209/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2721974657399/5000000000000:ℚ), (2763652690037/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(770172190917/10000000000000:ℚ), (774672975567/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-716408146061/5000000000000:ℚ), (-1432816292121/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86651, 50000, -1⟩ ⟨86651, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-928206180153/10000000000000:ℚ), (-185375436709/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1410873393833/5000000000000:ℚ), (-2808437866141/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-21321209527/200000000000:ℚ), (-106066066059/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9733860652641/10000000000000:ℚ), (973736430559/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13234459255671, 10000000000000, 1⟩ ⟨1654887120411, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-540171239097/500000000000:ℚ), (-10794521313231/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4027457420629/2000000000000:ℚ), (-2517160887893/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13349, 12500, -3⟩ ⟨13349, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-45093155087/10000000000000:ℚ), (-44194183077/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-45093155087/5000000000000:ℚ), (-44194183077/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(56616934100111/10000000000000:ℚ), (28505368009657/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56526747789937/10000000000000:ℚ), (1423058691329/250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(171276045803509/10000000000000:ℚ), (173043936865607/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20812728858401/10000000000000:ℚ), (2117396476831/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2625966478209/1250000000000:ℚ), (21077117939811/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨10215607867911, 10000000000000, 3⟩ ⟨82293891862417, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-26438908141/1000000000000:ℚ), (83116471319/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(182698104741/10000000000000:ℚ), (191601573451/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(574779319/80000000000:ℚ), (4720449197/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(39113368497/10000000000000:ℚ), (41746182789/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1211622474791/2000000000000:ℚ), (1213484836337/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547982564759/625000000000:ℚ), (8831773391723/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10530132231821/10000000000000:ℚ), (5484828862289/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9232526188231/10000000000000:ℚ), (1211019140103/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1158954944591/1250000000000:ℚ), (9729899303613/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(23153581361/78125000000:ℚ), (152755523823/500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15173984096757/5000000000000:ℚ), (32830704297659/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-934727152201/5000000000000:ℚ), (-1869454304401/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨829489, 500000, -1⟩ ⟨829489, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-530494726107/5000000000000:ℚ), (-1059007833763/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6829260633191/10000000000000:ℚ), (3421019782487/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3916199143341/2500000000000:ℚ), (1959424569589/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1029508401091/5000000000000:ℚ), (-20470255567/100000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-1221581676473/5000000000000:ℚ), (-609099721703/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3916199143341, 2500000000000, -1⟩ ⟨1959424569589, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(37738208463/1000000000000:ℚ), (198068898123/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(1573019736263/10000000000000:ℚ), (314757433911/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(29658260183/5000000000000:ℚ), (15002955477/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(29658260183/2500000000000:ℚ), (15002955477/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(989187543981/2000000000000:ℚ), (5255168183023/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (829489/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7278025342601/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9229827809083/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15173984096757/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5255168183023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(829489/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7278025342601/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9229827809083/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5255168183023/10000000000000 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary303d100To76d25 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    1<affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (303/100 : ℝ) (76/25 : ℝ),
      0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86651/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86651/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86651/100000 : ℝ) := by
    intro x hx
    exact localReplay431_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay431_anchorFacts.1 localReplay431_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(303/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))).trans localReplay431_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP76D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10233732492735, 10233732492738), (10469234390225, 10469234390228), (10706491973108, 10706491973111),
  (10945491832356, 10945491832359), (11186220857770, 11186220857773), (11428666227073, 11428666227076), (11672815395551, 11672815395554),
  (11918656086201, 11918656086204), (12166176280369, 12166176280372), (12415364208838, 12415364208841), (12666208343334, 12666208343337),
  (12918697388440, 12918697388443), (13172820273877, 13172820273880), (13428566147146, 13428566147149), (13685924366490, 13685924366493),
  (13944884494185, 13944884494188), (14205436290115, 14205436290118), (14467569705627, 14467569705630), (14731274877659, 14731274877662),
  (14996542123106, 14996542123109), (15263361933427, 15263361933430), (15531724969479, 15531724969482), (15801622056553, 15801622056556),
  (16073044179621, 16073044179624), (16345982478767, 16345982478770), (16620428244801, 16620428244804), (16896372915043, 16896372915046),
  (17173808069270, 17173808069273), (17452725425824, 17452725425827), (17733116837854, 17733116837857), (18014974289715, 18014974289718),
  (18298289893488, 18298289893491), (18583055885632, 18583055885635), (18869264623759, 18869264623762), (19156908583523, 19156908583526),
  (19445980355619, 19445980355622), (19736472642889, 19736472642892), (20028378257528, 20028378257531), (20321690118386, 20321690118389),
  (20616401248362, 20616401248365), (20912504771892, 20912504771895), (21209993912510, 21209993912513), (21508861990497, 21508861990500),
  (21809102420611, 21809102420614), (22110708709880, 22110708709883), (22413674455477, 22413674455480), (22717993342658, 22717993342661),
  (23023659142762, 23023659142765), (23330665711284, 23330665711287), (23639006985995, 23639006985998), (23948676985131, 23948676985134),
  (24259669805633, 24259669805636), (24571979621438, 24571979621441), (24885600681825, 24885600681828), (25200527309809, 25200527309812),
  (25516753900584, 25516753900587), (25834274920007, 25834274920010), (26153084903132, 26153084903135), (26473178452784, 26473178452787),
  (26794550238169, 26794550238172), (27117194993534, 27117194993537), (27441107516853, 27441107516856), (27766282668557, 27766282668560),
  (28092715370299, 28092715370302)
]

def supportGrid310SharedP76D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP76D25N64[i.val]!⟩

theorem supportGridValid310SharedP76D25N64 : supportGrid310SharedP76D25N64.Valid (76/51:ℚ) (76/51:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase364

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase364

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay433_supportWords : Array ℕ := #[876853185322576425135904681784109623640271140476886588470563451494318523872954906596622513596290887419538459900413215291290501152692572785945233577125127554042570439942712791914900874588107423883765462825103968470175550008474654699246831046834584578844262420085358705359003558818921378215559776333590843724944218374353936699726693994554220077444484708515432094449648391749851821392158449862189693621080708516917875,
  817372955969457347971769340311322204410118880530561200986074399884550729248507991756349253591772508178699910517698504298984270091335248955434656320692134805568496237571064937068794747640629240106323246365263776521946298667519701851718754843093096498183955903821236973530171958644680832640928201096955826634378470968451876826679604103169253955550341072555846422624693855894998352414718075547534210056452971663691149,
  46287416517283564580077748328849013429811591063352098817089549877897349054636]

private def localReplay433_model : ClippedChartReplay 64 35 10 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2687400229477/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 35 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3143413615479099892123081203827408406479109172877164572971281490620496717726111430916147339208863991519329058585687612391007827298630860386927297363228245800640589165403216668399387243545872761293301220417994284959227783810665195216054428431868160 (-905120195016308788653/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3049324024791459547131867203494908099651274153373257266367117086475504341733041772970685199348265668649015267996389265485954140241438694593755099892033392322418923958144013007755770981064853849432332610564935195984092996051053231195999468863406208 (-878027840075281821/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2810375883870796985479669914898744069418348695243922198672389509130865702723454582326609796634369089506586733619395031849932254703455711156057056395169285709287572507269596637552113041545762411225263428775314430275400853742368131254988335414976772 (-161844934587299162529/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3002159700079542256785007654739266100523090268837002669919975098927701712372286592351050554532463552694129013704652645823922959793215508007140322506464017191118236026324935151585910460623532817879185650277034824721242645412452558062857183577796738 (-1728894511341776907/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3143670464269422951009258938596022990105510801532125403587004435606916617200140504219264909414535584150000813552692678755915091721435742539740492053301409400479413445112708964972000540936350195084524194836234244699252937045001135152649652850086145 (-226298530224841502667/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3133614629659875521941945361017273244510537360315122714437473501162124269120415865987780732936829585464231320568595741940855294534408050691479368015354134295382609535428715729299359498463312940787816456395976826059819855405222538535625402892333313 (-1804597235871003868371/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3101659603071524166464443778945121561542073574839826627239894855516012179568222543733575155127720828420605838760954151708276199231683868772173530245726289260397886512848192054494104619421533163751065387260825579054395511849648852336991250817188101 (-446548711905476778027/125000000000000000000:ℚ) true))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤35) (j : Fin n) :
    Fin 35 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough35 : ∀ j : Fin 3,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 3,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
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
  by_cases h35 : j.val<35
  · let offset : Fin 3 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay433_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay433_supportThrough35 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary303d100To76d25ProjectionSupport16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed379Ordinary303d100To76d25Projection {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary303d100To76d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay433_supportWords : Array ℕ := #[297638695124433332767145100200847467190614120640733384284028412215556955194574915010369131751340158291044113368999207982961435210023838791497111014459351767099779170232523529498345258718445608443100403634062598174770086678444146706389420516421621391300413094218713869639590328966239347114077762706655377674254205013561928672821151253690076832895985037477941001516707077068730055777368420752240031942774741331369263,
  487989705712084710879435563149248937311056093550763975694177036796059553525352699921537683222794015925534621059278031945644409132199404859617152780537532466660617566132439931223158835411151610754915447249756549586896320481156702883256103742746729484593162772900537032717969940933313734211753905665674658532670721247092190365007522631003238154398948108187697154185349696815784559561257933546228527011942798833345376,
  70755898878944198666227431418446089052571313292852101824461070906198914797659829189137956827443163673808989012589619329904492544113969571582129308079371568]

private def localReplay433_model : ClippedChartReplay 64 38 10 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8430945029841/10000000000000:ℚ),(258717267179/625000000000:ℚ),(49783550127/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(258717267179/625000000000:ℚ),(-52805488781/200000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2687400229477/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(258717267179/625000000000:ℚ),(193869811611/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 38 10 1 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3143464224666768491067293857856163973371563779160978662474510003117416218709724341195705424583099792404785458887118040632386846620753754916638619631440666315810712251896235765899536998193580908202928557817044860196165779223106691798018324895740034 (-90513473200976771487/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3064483104431326179509070608320870009435829443709613501001111723517608098017674447304209044115463895118969968063462307877903421695368850402132520619897031928675808951833978021456319588021498188800157613288680966447567093040299194374212117134237824 (-441196387172353899/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2872065774757595271592789857950408663125867595012594698361386947233736573122461784193686808194425700699202819907383406873846425709027267963453161917965827424799143167713792320677098058218145446639276603660443469908451584637634999852978829314228352 (-826987789491313719/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2966272159885537502769759794932976608860128616970063678922131285311947540507957581632891466827784445231656979607081713381847654504115010543026294998686908451640572995709657328838374275778871494575275807089385478845218438989883995771967304763695232 (-854113733870827533/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3143673016868697736372070557811063117720600007307366882902244495107634959280245511348591012356682063610136543608640433032645769445130668899839273109287333758543926888799521828520454724735696397029656388111901051531973188653686576172199955677225090 (-181038972261783243/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3058751008336736855231638216783640163931368348807196962338331509788989725891414888940516236083023074959784184439535006734158893028777095336397450568465170418899510139641283770498187347055202974169171301413795317145308626317290757474906170660155522 (-1761484520097217149/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2986547195458238547860988696563520339310920885974718946155253154835394684455479296082101308704276530644996983202523163079958010562834272527419749648104106653997851460693744790898960084895472883569229070609667689250717247031412034306429216997490816 (-429975879843012513/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3143312266869106392744762151753378111654261240121639015203996767711466022480555589441295934768388377458365176441225867247831185602755756168551437169477874057757493441691329933321017273450665574852593208781711232575218008459799148556905695562227842 (-1810181990393953779/500000000000000000:ℚ) true))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough38 : ∀ j : Fin 6,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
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
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay433_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay433_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary303d100To76d25ProjectionSupport16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed383Ordinary303d100To76d25Projection {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary303d100To76d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay434_anchorFacts :
    (11069/10000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    scalarEnvelope (76/25 : ℝ) (103191/125000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/(76/25 : ℝ))≤1 := by
  let v0 : ℝ := (76/25 : ℝ)
  have h0 : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21593/25000 : ℝ)
  have h8 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v10 : ℝ := (3407/25000 : ℝ)
  have h10 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v12 : ℝ := (28407/25000 : ℝ)
  have h12 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (103191/125000 : ℝ)
  have h16 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(1601451741141/2500000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(23370804347/10000000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2791481159367/5000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(6601451741141/2500000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(23370804347/5000000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(41147923870589/5000000000000:ℚ), (82295847741187/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7791481159367/5000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7791481159367/10000000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2752624164293/2000000000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6601451741141/2500000000000:ℚ) (13763120821465,13763120821468)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13763120821466,13763120821469)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(2500467257307/1250000000000:ℚ), (20003738058459/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147923870589/5000000000000:ℚ) (20003738058456,20003738058459)) (right:=powerIntervalFromScaled (82295847741187/10000000000000:ℚ) (20003738058456,20003738058459)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4605944459177/5000000000000:ℚ), (4605944459179/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7791481159367/10000000000000:ℚ) (9211888918354,9211888918357)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9211888918358)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7267151948289/5000000000000:ℚ), (7267151948293/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16309218222287/10000000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1087281214819/2000000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3949980636379/10000000000000:ℚ), (1974990318191/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2732848051707/5000000000000:ℚ), (2732848051711/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(394055540821/5000000000000:ℚ), (394055540823/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3025009681809/5000000000000:ℚ), (6050019363621/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5534536909059/5000000000000:ℚ), (11069073818141/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(394055540821/2500000000000:ℚ), (394055540823/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11068998017107/10000000000000:ℚ), (2767249504291/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5534536909059/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2767249504291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3588292107203/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21593/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using ((by norm_num : (11069/10000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2767249504291/2500000000000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay434_rateCell0 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21593/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) := by
  have hpI : (⟨(76/25:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21593/25000 : ℝ)
  have h6 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v8 : ℝ := (3407/25000 : ℝ)
  have h8 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v10 : ℝ := (28407/25000 : ℝ)
  have h10 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(20/61:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (103191/125000 : ℝ)
  have h14 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/76 : ℝ)
  have h18 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/76:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (5/4636:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(159910722591/250000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(916385001/400000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20562276533121/2500000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5572268243249/10000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(659910722591/250000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(916385001/200000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(41147462691267/5000000000000:ℚ), (20716983879003/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15572268243249/10000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(973266765203/1250000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(4399076471/3200000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (659910722591/250000000000:ℚ) (13747113971875,13761512737570)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13748715106028,13763120821469)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958243337053/10000000000000:ℚ), (50123436331/25000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147462691267/5000000000000:ℚ) (19958243337053,20003664308614)) (right:=powerIntervalFromScaled (20716983879003/2500000000000:ℚ) (20003700070274,20049374532400)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9209808894281/10000000000000:ℚ), (4607184307207/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (973266765203/1250000000000:ℚ) (9209808894281,9212294851250)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9214368614414)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(580049934777/400000000000:ℚ), (14584424464233/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14336171848731/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(4072476337069/2500000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(217198737977/400000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3945303190941/10000000000000:ℚ), (988644977633/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5415575535767/10000000000000:ℚ), (219950065223/400000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(392815692793/5000000000000:ℚ), (790191105719/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-366266591939/2500000000000:ℚ), (-293013273551/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21593, 12500, -1⟩ ⟨21593, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-938493234213/10000000000000:ℚ), (-187423857209/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-57248087287/200000000000:ℚ), (-356105328697/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-216878152329/2000000000000:ℚ), (-1078869747627/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(970643639207/1000000000000:ℚ), (1941997707499/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨659910722591, 500000000000, 1⟩ ⟨26405806964567, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-539718964957/500000000000:ℚ), (-10785306139697/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9965218430947/5000000000000:ℚ), (-19930436861893/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3407, 3125, -3⟩ ⟨3407, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-46579034051/10000000000000:ℚ), (-45659883509/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-46579034051/5000000000000:ℚ), (-45659883509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57010736019303/10000000000000:ℚ), (57407277047467/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56917577951201/10000000000000:ℚ), (57315957280449/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(173029436971651/10000000000000:ℚ), (17481366970537/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10440071657041/5000000000000:ℚ), (4248467785657/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2634655440993/1250000000000:ℚ), (21146631092363/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨41147462691267, 40000000000000, 3⟩ ⟨20716983879003, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-266487778281/10000000000000:ℚ), (165095400341/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(191743587541/10000000000000:ℚ), (40163349397/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(9456082347/1250000000000:ℚ), (79414587333/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(20484051289/5000000000000:ℚ), (43668109159/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1511355022367/2500000000000:ℚ), (6054696809059/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547913363843/625000000000:ℚ), (2207606706639/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1314852295177/1250000000000:ℚ), (10959474699481/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9221441843291/10000000000000:ℚ), (4838841969563/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9262409945869/10000000000000:ℚ), (1944270409657/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2932845838359/10000000000000:ℚ), (755906737369/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(7658360390221/2500000000000:ℚ), (33146481554327/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-958660486801/5000000000000:ℚ), (-1917320973601/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨103191, 62500, -1⟩ ⟨103191, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-214086614971/2000000000000:ℚ), (-1068382677331/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(51/25:ℚ), (41/20:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1349988914549/2000000000000:ℚ), (845362349723/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(973266765203/625000000000:ℚ), (7791481159369/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-524140225963/2500000000000:ℚ), (-2084252835021/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2502406179557/10000000000000:ℚ), (-124777057597/500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨973266765203, 625000000000, -1⟩ ⟨7791481159369, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(49872531011/1250000000000:ℚ), (52269168067/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(803426888701/5000000000000:ℚ), (321529864179/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(61721667401/10000000000000:ℚ), (15610049589/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(61721667401/5000000000000:ℚ), (15610049589/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(5133735443029/10000000000000:ℚ), (1361442360291/2500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (103191/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14584424464233/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4607184307207/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (7658360390221/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1361442360291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(103191/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14584424464233/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4607184307207/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1361442360291/2500000000000 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary76d25To61d20 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    1<affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p ∧ affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (76/25 : ℝ) (61/20 : ℝ),
      0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21593/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21593/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21593/25000 : ℝ) := by
    intro x hx
    exact localReplay434_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay434_anchorFacts.1 localReplay434_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(76/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))).trans localReplay434_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP61D20N64 : supportGrid310SharedP61D20N64.Valid (61/41:ℚ) (61/41:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay436_supportWords : Array ℕ := #[124380287404134135686095060059477013369202671849443059288211706574071895378563122036329925851458133427722338777241237646917185796001192947423280676051164940602368251092322239702229568025473399792176636355466365279892858901966684724386438930408428029160765478495026346771035456646632514386238432844372412342790999962921511165741183148242299562354616286630548937433115871913341912053106476654885022050845790818166763,
  376836826714451396728799405510502150356524663148992456927559284304962750847372811525928420875614682309358625746752942203996513490727629609350317931398656467101035118614748346830689931112580717517308209719922113575736507131042037881689848750349911930994751000026104272184748643646179992658124087051695996494426660323988651298990358293427289559586625322491430466136494420487597063320637671816987005018709266359571509,
  1670693879986632258840430498863438379351457636467907823725680479517204828188882054276746062344543259290416274669023028902627385805126818991805912244987523570651423468211212260420368]

private def localReplay436_model : ClippedChartReplay 64 39 10 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay436_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay436_tree : ClippedChartTree 39 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161333487516562492824207800724433947765096138384874250035409157923514908129960305559783778620551595415846453179781817432669585023507885263586694955543356502257576322921692667378099053169678674921471782091856397879485032777064950562249925320208640 (-1820560134297384775443/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3067279971828880453592762960897182454040808164695142354224918989288056746076002847831477357919687322596087060350519960646547324644756280798473632783198368246673577228482786745623691195789946529942259617993786475027529368944476062625061492844994688 (-11039976304492071/3125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2826059496614763837739462534009457648830741271523172420627784663431748672305766283183341004516016300506353952393918650568271099126347173683810734808061647600317793955670857969813504051743758134669012381349239437215267382155045890345093163763400834 (-81374065942955679/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3022538115922884038795620732259159649753973551422691456180110568374286826657610908702861616608362267794369797580906760503344961579741285136833236991287687388817030050672636539996624492274029173419893429664038508091192294537340056266647759829692546 (-87031504713825387/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154046728228787906919990840726998993406247755075628207015991568540903782116379622223589280192397561288703849367230978196330831047063393501817228271491156194273803584292141174137742963132192220397292342993305154012707609865406633399960591406006529 (-90818188630146027/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3150422922853831898202993014228605960888772142429263446242654698897386900353004930273874152398129477104452222829186179870617410825328888709935033650555836315178180073919151456279379188570436896572547049254703063217582919149898959185439015459336449 (-181427689285528904091/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3116555504516744318746815689175506667309208126812676765862900864338794093825528830127717794065874517482466330743491989538318549036028288867904361490991444035932720532130524857635255627642843034445698615873484262528586266352690282042153026060091653 (-897386585680574005059/250000000000000000000:ℚ) true))

private theorem localReplay436_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay436_model.capPower j) (localReplay436_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay436_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤39) (j : Fin n) :
    Fin 39 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay436_supportThrough32 : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_supportThrough39 : ∀ j : Fin 7,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 7,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_support_checked : ∀ j,((localReplay436_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay436_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay436_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h39 : j.val<39
  · let offset : Fin 7 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay436_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay436_supportThrough39 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay436_tree_checked : localReplay436_tree.check localReplay436_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed379Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay436_model.core.parameters p X localReplay436_model.core.orders localReplay436_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay436_model.core.signs i (localReplay436_model.core.orders i 0))
    (bank : ∀ j,(localReplay436_model.bank j).eval (chartPoint p X)≤(localReplay436_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay436_model.core.orders localReplay436_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay436_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay436_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay436_model,asRow,Row.eval]
    simp
  exact localReplay436_tree.sound ⟨hCore,localReplay436_cap_checked,bank⟩ ranges localReplay436_tree_checked

theorem exclude300Mixed379Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (379:Fin 409)).1 (representativePattern (379:Fin 409)).2) : False := by
  rw [show representativePattern (379:Fin 409)=(localReplay436_model.core.orders,localReplay436_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay436_model.core.parameters.k:ℝ) (localReplay436_model.core.parameters.A:ℝ)
      (localReplay436_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay436_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay436_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay436_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)+(localReplay436_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay436_model.core.signs i (localReplay436_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed379Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay436_supportWords : Array ℕ := #[329545519763116802689902605090989185331844330719732618886159971039890260254231059380409394766507454322269510958029272683342155641623813442717531321438537574441248510607429729565011892691033600918936345844896750563762732880565420459976620342467290657934374565803697594561959964115257451963976680964290064490101842597341320323288493988841120748394365944579878879902023662095814809889251578216567870749858517504439398,
  505986139270160158567548871539076735682074527100332028507918361571160527427124034062952857403753162060355832433303175841275427560751013485847481105583137920479018710076185702033277462981203177821192737702998988380703085540286809143986644373302894119151500767059061491187965746878514662699275585310215483597261348332961375839487288120002449334000429107955586039762919936021502903986838203375966256610177377536890192,
  11062475375993328643271833105110814998439538557322138944720115242921954609430800056089838391068488556508]

private def localReplay436_model : ClippedChartReplay 64 36 9 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay436_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(32264858173/78125000000:ℚ),(30919552373/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay436_tree : ClippedChartTree 36 9 1 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161236879448079961608027001149222672132635650290652413073699449325774329888495253992964962609665312718084779560889130235860291131651857053584442277904199016000457431847975068668233664551995209892643892897437484713061300820596488289200072559353986 (-2275630608576467841/625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3083134400348826902837713784451273906366760585606767824462478496460681431050384335440706030774535793669094403355844976832215970340961866057191097367420113245161671080520080792719242827769545475582504286015391142325545633071289394573697635978993792 (-177552653722426389/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887844042050191245336655579925960423980228897607069303209883207631435420535903656093535441443263774559574984031491086353225446922161361063930591346352606417301336848789372950747569571277676345189919114215030583075679287047481789917945933386313856 (-332612395954101191457/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2981684650120786189194762181177288164951916774707742060578759303799971206439148926103441422270546728440565853502761808183423805737096073320481013429740300021715667349001333902529393130942596306577632756815071662205137536747676810987323986620989568 (-171710325226755393/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3157199631131353634874432532073746262321083937839237672217457738842535822887902579638596489317361403761265134640454520525039360048273134833977714190892377096780839539918207586663281646286322888628235282488528000663801842311076812774814414092005506 (-45454485986316981/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3001786968491516810347551505017895321333715287366177946852676985192967244998916356334094531674401185834514441158541474876908608397009417079401048529670153886604520504553759260962351649971069652122633542515899180623977217681547326029452180254396544 (-172867987271648289/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149070956880634193524600897257409498443091026492276370891644793971468110208072636676597498724413433765059505315889983946554306739549881094796431176412039365352820674466585831231907033372704308187601529346347827934509337726024049558641717434769538 (-18134983061457057/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3148891337241848029276055337139188430971099371245582919395645385978037732766768583471375703441191093897521172506900976317397315507537760674267230510644060769230317385358357126435517854498687277006921026321377876865298415125581399696800735769251970 (-90669742574032467/25000000000000000:ℚ) true))

private theorem localReplay436_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay436_model.capPower j) (localReplay436_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay436_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤36) (j : Fin n) :
    Fin 36 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay436_supportThrough32 : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_supportThrough36 : ∀ j : Fin 4,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 4,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_support_checked : ∀ j,((localReplay436_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay436_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay436_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h36 : j.val<36
  · let offset : Fin 4 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay436_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay436_supportThrough36 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay436_tree_checked : localReplay436_tree.check localReplay436_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay436_model.core.parameters p X localReplay436_model.core.orders localReplay436_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay436_model.core.signs i (localReplay436_model.core.orders i 0))
    (bank : ∀ j,(localReplay436_model.bank j).eval (chartPoint p X)≤(localReplay436_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay436_model.core.orders localReplay436_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay436_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay436_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay436_model,asRow,Row.eval]
    simp
  exact localReplay436_tree.sound ⟨hCore,localReplay436_cap_checked,bank⟩ ranges localReplay436_tree_checked

theorem exclude300Mixed383Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay436_model.core.orders,localReplay436_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay436_model.core.parameters.k:ℝ) (localReplay436_model.core.parameters.A:ℝ)
      (localReplay436_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay436_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay436_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay436_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)+(localReplay436_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay436_model.core.signs i (localReplay436_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay437_supportWords : Array ℕ := #[309031380641802692392310132362773730367138782563928149822991614177421742501896212162649406089545747174756581821596150429532001155290635936468757222675443076756376066359225084772279326554613936404786182458168821022857195251042240261961001465458234652649149628312284995062554270161761500073940765056986385933921405780582716752963961461155269802430819165182698202807538587191273658004661207925949132474603313153004164,
  424380883457768874197264542993736164421857543785120878620807508126780242657776885945785982534017921065088121141088968472963915245366363167685259349887389879521905779358943232356229495741074371726956488541651513217748073299791492837249406098529891360180042723736023449996193781007935907677531269377606737394911623907119718349979713026827111468676594695004245215187942336196701424259828878802292470141672562784786520,
  553575123228743737389846543503011636512107191420737848888549347733275379489883151436889098250590264932085062424506434517739422121309079858947697704570318794405305230258204390184268586553188214993702216906341431170737993735985309879020190277856523835613968115748692494693148469320659027515530446146115204010096063810953884489791212156271660985125349660582076692492700942867111397184102782094574750986259491655028918]

private def localReplay437_model : ClippedChartReplay 64 48 12 1 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(345247939397/2500000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 48 12 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3089584506153794631103831931740195962330879083852369438227697402984094029111492360065872656581258395935341171590263326567475440948695499722507485272687998918432770362045262704959214989271737248290065943901864025550383589923462170432155587166175362 (-44481025632745879179/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084348291538787567039189979720036725151159386945726050536910869003526355662528694566513719842345590912298106352016930431953859103214470482872383275646552864958296803965523218375116807833696254086192957490873258033077320525613960079401984663343234 (-44405639873763687/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3017388429213915994642572448776754849670466738178930922864784082712734671672701915665056234655629636194527986964228488052230400925750527465919437159232924009801747598427010878238603580869987452073767719019661779685055787146446820249824313695568000 (-868832249642578587/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2823833603999957399688745292732123015408439890890732917314085255551704035886477715961687392582999942130326159507786757908328510788950291693434759613245023532532134866782525473609559839759039040252018436425493641351790169176938643419948623442768000 (-32523989617423291293/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2920237646869092230964462363257788759953778873493009707199033177188737823648781591215450959870445430392769458271693100711519240165245592402061461872247352760540205217078653277433823928763976706246314320476027196798592783501237442122608409610268800 (-420429241020230559/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3088480220451074264768986025622625579206735606890763705128447646468623202836874644031966668262160550493558409802347170943064073876522483061251318696972786212701201384522198548995531046832691111958974444392683083114195968733570355887580824652779650 (-17786051414587089/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3079155392970662635065413415888344919003457719285851183558280925442701407935532542762017741079582390628576976922261352925995982980176952088999839111056501540409944063164770626552235925926729827955014753271899985160891836388660467531315400621076610 (-886617542647422483/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2986726997425543996293754622769560527022058955766290598931253685161998447264699309466194723342709933272945741946739980415163516631410625575204781501986321956372692191319877763347299202023449052230828509530343834311546853252430020781528931661238402 (-860003544136767141/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2940978766231879058747953654482570106186903390011868412731248436753195824089679132497669409458591583539616169227167353747722154720997767860293566839945195309819282725158473198000896932341551413110173646041950867169042888934420653733885149054435456 (-2117076792998973/625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082736325096569984409660820374626729055447019083095327628162105788844068899546360496689381344287525009846603641323406360189678504722170951091326435591182987828161305119301662335062568879258759192620688471245429603833115774452394642152521957298306 (-443824314443688243/125000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay437_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤48) (j : Fin n) :
    Fin 48 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay437_supportThrough32 : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_supportThrough48 : ∀ j : Fin 16,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 16,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_support_checked : ∀ j,((localReplay437_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay437_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay437_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h48 : j.val<48
  · let offset : Fin 16 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay437_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay437_supportThrough48 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed383Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay437_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay437_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay437_model,asRow,Row.eval]
    simp
  exact localReplay437_tree.sound ⟨hCore,localReplay437_cap_checked,bank⟩ ranges localReplay437_tree_checked

theorem exclude300Mixed383Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (383:Fin 409)).1 (representativePattern (383:Fin 409)).2) : False := by
  rw [show representativePattern (383:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed383Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase397

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase399

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase399
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (3:ℝ) ≤ p) (hb : p ≤ (61/20:ℝ)) (j : Fin 2)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![379,383] : Fin 2 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact ProjectionCase379.exclude300Mixed379Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    rcases le_or_gt p (151/50 : ℝ) with hi1 | lo1
    · exact ProjectionCase379.exclude300Mixed379Ordinary301d100To151d50Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (303/100 : ℝ) with hi2 | lo2
    · exact ProjectionCase379.exclude300Mixed379Ordinary151d50To303d100Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi3 | lo3
    · exact ProjectionCase379.exclude300Mixed379Ordinary303d100To76d25Projection lo2.le hi3 ordinary P state.negative chart
    exact ProjectionCase379.exclude300Mixed379Ordinary76d25To61d20Projection lo3.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact ProjectionCase383.exclude300Mixed383Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    rcases le_or_gt p (151/50 : ℝ) with hi1 | lo1
    · exact ProjectionCase383.exclude300Mixed383Ordinary301d100To151d50Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (303/100 : ℝ) with hi2 | lo2
    · exact ProjectionCase383.exclude300Mixed383Ordinary151d50To303d100Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi3 | lo3
    · exact ProjectionCase383.exclude300Mixed383Ordinary303d100To76d25Projection lo2.le hi3 ordinary P state.negative chart
    exact ProjectionCase383.exclude300Mixed383Ordinary76d25To61d20Projection lo3.le hb ordinary P state.negative chart

#print axioms solution
