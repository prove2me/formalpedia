-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.smul_mulVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:34.963683+00:00
-- url     : https://prove2.me/submissions/f91aa315-77b5-4f75-b07c-78b445310b14

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_0d.hex_f5.Thm_GlobalTheory_Ker_MovLev_single_same
import Theorems.hex_85.hex_db.Thm_GlobalTheory_Ker_MovLev_single_ne
import Theorems.hex_01.hex_2f.Thm_GlobalTheory_Ker_MovLev_kill
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_Ker_MovLev_smul_mulVec_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (c : Af D.host.F) (N : Matrix (Fin k) (Fin k) (AE D))
    (h : ∀ v, c v = 0 ∨ ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * (N - 1) i j = 0)
    (u : Fin k → AfE D) : lf c • (N.map (finPart D) *ᵥ u) = lf c • u := by
  have h1 : lf c • (N - 1).map (finPart D) = 0 := by
    ext i j
    refine kill c (finPart D ((N - 1) i j)) fun v => (h v).imp id fun H => ?_
    have := congrArg (finPart D) (H (pairA D.host.F 0 (singleV D.host.F v 1))
      ⟨_, rfl, single_same v, fun _ hv' => single_ne hv'⟩ i j)
    rw [map_mul, map_zero] at this
    exact this
  have h2 : (N - 1).map (finPart D) = N.map (finPart D) - 1 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [h2] at h1
  exact smul_mulVec_of _ _ h1 u
end GlobalTheory.Ker.MovLev
