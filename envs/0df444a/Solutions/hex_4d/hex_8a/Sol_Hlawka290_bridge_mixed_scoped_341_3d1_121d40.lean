-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_341_3d1_121d40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T19:19:36.960974+00:00
-- url     : https://prove2.me/submissions/c1654ec4-92a7-49aa-9a14-7afde0a1f7ef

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay91_supportWords : Array ℕ := #[1000588426177006562595319883621562854691068169231452328634462591089431908392728551676859851417521613189883690562113514084065575409074104657905970374275095514768463834092423485260289627930380221093371899069347735308727484757185631857628625251344622610478354147719804959226331358762199476333396175470053020202260626613736906418444068630271063283646333838547721417178066514770011251780557521811608498426042606267743192,
  937012261260158997300122745469742262958544391768407846880530622396437968181511180047024530536430800899191128003080877058827327631857824667177268062267404443622689284237201909943825628776110529041793992177244810973065435393347297402067914252913769186327398133211198866781999708711914314620275537164329973356190314299299567348855005891940106067711735233696861915349642930447296769564474736935489764751425325051333390,
  83105124800133609921693469323913664583824510563114036262952991305664566709710074694851650147620127417736637058470392997968542365428718011292627782735784539872531160200951559312350485369593697736681671953251727264913096115903363555239110485537021046185721162462444132480775522503029859136550837310108273731707621890790644092475523454634563456913529620381817618080]

private def localReplay91_model : ClippedChartReplay 64 46 12 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay91_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(-1312061052971/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay91_tree : ClippedChartTree 46 12 0 :=
  .split 1 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090283918355168899053388548910338377707450949431503546965876642574886880382912238384169412700582470482686659758743035920704799788285112565112462644233626829877021021051473738938957035177335996521851663075575396889115208837850046080908781476974720 (-177964381926916209/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3026763214708711542344385641357747608658073284174810703323751957029178479638329819833709904443412779433714386968569615821272763564145931976060434775872255109132498933457576605600169204206712901335310355329640154607828737786363891410428248397459584 (-435765816879532119/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2881466242526730119280573788716019279370817444905612451589434917768050548501826997524544191811346522448079824379382915897921662444984256333525262100960901188733384494680991623847553365986703078904113990699812769798944328922895854625453168165130370 (-829694591355984189/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3006188483143571297694609477626306110597019944922180330967138856665163807354289246957446963070513384324851750548829634006624334934232771622501894869980210716253613314196011418261679933134915684053610228119078199436239638963027768292294578046410880 (-865607336626928283/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2873138726001867002363997286507050776169523137532007954968502478197430115199304897994543448091140936348807594897624801880493301109641587852033698102446325265317792456179047440641354121095079262225613667635006995569211530126327538325833848303210624 (-827296729501658127/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3080037810911901477713443754436756271579755213444206083231694935270698467248882995421280994252072678746943478567328909617541801628678388376347303744867438451102386749497303882050345381402855329878879210145199339297485198380380455467906037228593280 (-354748644586775165307/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2928329647040431219710960442415915919938098236531305248975409354263915925572498589759685742618854366817730622547274575963527208019408755566250343324487735435735208838561032150710190332331550579208851243070101482143757717802620354834890885302190343 (-8431884977874186393/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2896806582762060261649697668092939463892998066930205673013380731998230284891654389698444876889180231255641209337316634933932423535946005667840262383765383681550906940597655388971154516144562823192682950322349408309875595224099366688542163788992640 (-834111697182919707/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3088525437923947585237718576103906058684229048815715585530821872155329072032324560536994764447516625279820902047965088355925952454682621388957175957362852390943285444295962450182305506242922870653387747865163227759315899322662977812400274248958217 (-444657787989172947/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3079469545010018080863956521974606728753115775381927932612355502620522712535931869691895609474398098964747649122700601582190833583814265399304227476850123564683588600761792496298236054116830843694189744623742090263976334327771061644285993439592713 (-886707994278906381/250000000000000000:ℚ) true))

private theorem localReplay91_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay91_model.capPower j) (localReplay91_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay91_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay91_supportThrough32 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough46 : ∀ j : Fin 14,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 14,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay91_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay91_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay91_tree_checked : localReplay91_tree.check localReplay91_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed341Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay91_model.core.orders,localReplay91_model.core.signs) by decide +kernel] at ordered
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay91_model.core.signs i (localReplay91_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay427_supportWords : Array ℕ := #[1021643922648743805956398874001106309444577034915084153021507504375718978338022382756759947204447815746218230978543321268142186182285355766632366412174056918411621042006984109819297317013051654637787463624425017365886788768811714255415674271789517807199650607674623153118103150287013046891771494620425364929615221632734032298415617319366868973256811523229915165720864711962833956912914285534098861955489164011235185,
  547765375300035986784825479010023767078537677357482424770822202881223154754821411088869725333227973416324212698515468943424158200846664391557241323444588236712361614234239866901096109134309664820875203933662457427129210167689097489780204628537598729755363126272872172540829913733803426527536366691273172623429366373902704339828973008760977163127942442412460370690702218443570245215500555609712373328942243783939055,
  169604851896601451471751626573099006121361954548994569661663639574719908854314481274653935578202819486274214120873835498945715181219436997158496848441454512176744087729152487207878774767394549740278811683712883924908059352406804081143727647042199322925154560680015934987563503469329959964202997573203425122503234047900086917251653003841515925195877670194985393037]

private def localReplay427_model : ClippedChartReplay 64 46 6 1 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay427_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay427_tree : ClippedChartTree 46 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107921858407390888910676159839788580722363312931775481586275136665571121558812926633955346318783373114958347496924830886614144689462968719692832008659007137565058476674612215747571768468116047656263890937595718328285339415732292879963853395914880 (-1789801250530158376659/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3045676282286565669955083138448957492657406924166555598834723276869538562472319804219642837276396387354992918228517275994315509734881283085711103163842394585903936620996264795941113537538975157958641313872646574859659302959457457391412607593853056 (-109622188573571073/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2898588297056071064037230302179634879349193927091618058333191112463467573608526497977407266131480359532085552697318316360338880874905526532453791710568357857873153567694870514760262262126619828895720884700459227963851833880982269071299481442922626 (-834624724556065851/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3023133027835567787032224485782007364780895189846970799124865923909394139416434148940217596144290497589508469234320442133904968838229480052248403621804759639536338543542197775774495765143208339921872636547594166987941016492924217896220893453295744 (-435243172727524113/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887338419018273092881553910716781482149876231083043846182144184736644849036791989457695310112108644636771360673393940467043756802217351956534996103329386824835012742414756407323554292392110680171119670670250473074188085667058668618262720012828802 (-831385420533551859/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3084252178362001391534913331734865244882043958204942032519546342692621806874010115853038461165473428448795854017531204169113437717140008558636518431478108713254305998322356390439357278064676018039705759979529518404142292079319913333781333207990400 (-444042561501456729/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2951568667122409780510961679008312125400407616367303870795526854205861585644127366226150213031362240354118662285154216837591027873912585177176287279814699290403951703318360454030266190853062455894304697776409098003351309888695895713750191254917248 (-84987998673600411/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2941019217116309394926435573743869183459843482523287277489385927795561835606130588891443158687393871489734657732253494871396527283778797712232844598308460312327708921978938178049323260027606849019736710470938003770096033920093372885575831999480068 (-846842352295005723/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2910214396970698957725867742191276522940229755605308559178388132871987595475492999632301213406797094038052911431730075960074452604730921244228515562766185322835802934423798079449073398384370879937689274231325577572657104776355015589049032233844864 (-104746546769446647/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3106702419221046637458970448973867537187026007745213791795203620891383779741799635665556158990637402155953136058406407038316674355311311012943688478140054285027641326283667460841572050785494781743486044310946224066528872691755610514710170656833797 (-447274736750855481/125000000000000000:ℚ) true))

private theorem localReplay427_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay427_model.capPower j) (localReplay427_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay427_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay427_supportThrough32 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough46 : ∀ j : Fin 14,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 14,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay427_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay427_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay427_tree_checked : localReplay427_tree.check localReplay427_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed341Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay427_model.core.orders,localReplay427_model.core.signs) by decide +kernel] at ordered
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
  apply numeric300Mixed341Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay430_supportWords : Array ℕ := #[1055568239635520018221755123975202826453782068537849453655855644721799695482610730033699885971208139194788169821718568256914451195144349127020821045004518063753346057349193363151996376064796909186519120706778300668630639881418728330030525812238473497646303073178024131356276773249372018003509066720351860763408024755573365252993587362172305718915857835455223539378166950288070928708198509799413334222278343246863928,
  1068105463655869673985700002453643010445195313914286653357410045030134232565771203029570730617316945937195249119835349711561953383735750498542884176053150684945196293104785360219147220095871170623608617131449896064212295524046531860490803537681235766562919703804122091871860304218140925173627516508835202791609088326899028835964303303332136484095560442980252787273463029526439602332069677112374628787834153554390878,
  13128358304729945037707393933784861622243738123131292798991737115461295790650096452988981992570403309786272886603777184296534378531770732927532338124850000250741872055079081807131315730925652849776168690479388595820416184886620477121386076071679904862442815077670213745765691324434464746147394078122838649299104724201920930968903878342198058131271932891509446743472141368533858995322023138]

private def localReplay430_model : ClippedChartReplay 64 47 6 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(672315176979/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay430_tree : ClippedChartTree 47 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3125772133044210075620589976870251549417473266141910069876000755690728366394426513617335006667097263081431859026068796286416598456984272972634330528533874621280371140180578003978908079132690408803481510360555506940988081918382743335859067250716800 (-1800080888398027554243/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3060627793930278833847940637987856039807005446703074465049605807417126664667563638678454187530053817955961208910836628361224945875679453933651094462686543355144291601227567516674763553850351932952418115614147215755545792490935322073624446409838720 (-70502613385561899/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2913781993067740747417591664950962984069067364772776134499127606128765738927975596658690610533213346274305419745798729068735520410840604936140136952184694129028268781690446561912978666153363920939008595674324224981688171847686664762995522656374914 (-6554684586716815107/1953125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3041356268482794958986386571739521124988593375955278826295203583547549627935792843734942875073502752905300059342665859367576723668341023228114963079943466953377832354527710881776074393148310353478013947959221462920690901379717785809013145494401152 (-350293440715302171/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2900833776963274663771968080296538914973089021890474140206812280497580226537611339944296960451400468065566131801618156286125324943979212469886796284831137071590843580413168825772105265416430499293518902656961142562190338611410895788172149952585858 (-167054257771804923/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3101181876303112745994737948061656762583600238067950545392939386990084236142506951428677080486884136071176185553454867393928913803262716336201427699616789086407991245645495899101603787420822892386785330971068842261444898901190895207041336076202112 (-357183960547993929/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2966938049686227139856534825970960870645236739543938985079984558007494250535960643190847588999445659007059370396927708760067040297823258278718236221913338312858358388214380244181055980806790347195845467948227407211823840191725348063941017172119680 (-341722190996215047/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2955784519247598093934941269477127535506543807992565676950080279673316540556560375650595034293063169890500984801969097633344681574531505793249111687537470861104522521788023394167145790591045910369497554385160284243667667317178645023647934398365956 (-340437559236214281/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2923932742695231379898024345395352825108493505093782809999127734128638389248464254489397985535206448628142114155845251833947292433933240503172565365579276895142216143784519666898016526468584572289305552733626836521254279479369733997850119464906880 (-5388303776019/1600000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3122174478788357822360219766073152055631472504769018435305806432386284262349175673403274939453377734246032501136976594838331849761299346444625758236720554654254428445022780740472593150297593383024841807028976293315801541522852193405458785349173509 (-359601815949223929/100000000000000000:ℚ) true))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤47) (j : Fin n) :
    Fin 47 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough47 : ∀ j : Fin 15,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 15,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h47 : j.val<47
  · let offset : Fin 15 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough47 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary151d50To303d100ProjectionSupport16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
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

theorem exclude300Mixed341Ordinary151d50To303d100Projection {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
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
  apply numeric300Mixed341Ordinary151d50To303d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (3:ℝ) ≤ p) (hb : p ≤ (121/40:ℝ)) (j : Fin 1)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![341] : Fin 1 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact ProjectionCase341.exclude300Mixed341Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    rcases le_or_gt p (151/50 : ℝ) with hi1 | lo1
    · exact ProjectionCase341.exclude300Mixed341Ordinary301d100To151d50Projection lo0.le hi1 ordinary P state.negative chart
    exact ProjectionCase341.exclude300Mixed341Ordinary151d50To303d100Projection lo1.le (by linarith only [hb]) ordinary P state.negative chart

#print axioms solution
