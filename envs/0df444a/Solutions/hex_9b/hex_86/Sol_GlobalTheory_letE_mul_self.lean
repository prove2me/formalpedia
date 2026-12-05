-- Prove2me | solution 1 for GlobalTheory.letE_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:39:11.700617+00:00
-- url     : https://prove2.me/submissions/ce7a95a3-45fc-4577-a19b-77a527271d69

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachOperatorProductShiftMemLatticeStatement
import Definitions.hex_9a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsEqOfPowPredEqOfValOne
import Definitions.hex_ef.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaOperatorSemisimpleOfConclusions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
theorem solution (i : ZMod n) : (letE i : LetA O n) * letE i = letE i := by
  funext j
  by_cases h : j = i
  · subst h; simp [letE]
  · simp [letE, Pi.single_eq_of_ne h]
