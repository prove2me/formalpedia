-- Prove2me | solution 1 for GlobalTheory.KFourier.coord_mul_right_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:39.325558+00:00
-- url     : https://prove2.me/submissions/fdffd377-74f9-423d-964c-a0d713cc3520

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
import Theorems.hex_8c.hex_a6.Thm_GlobalTheory_KFourier_coord_mem
import Theorems.hex_fc.hex_98.Thm_GlobalTheory_KFourier_toMK_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KFourier
open MeasureTheory Matrix Formalism.REAL
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (a : KG ε) (c : Fin n × Fin n × Bool) :
    (fun k => coord ε c (k * a)) ∈ polyV ε 1 := by
  rcases c with ⟨i, j, b⟩
  cases b
  · have e : (fun k => coord ε (i, j, false) (k * a)) = ∑ l, star (toMK a l j) • coord ε (i, l, false) := by
      funext k
      simp only [coord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toMK_mul, Matrix.mul_apply, star_sum,
        star_mul', Bool.false_eq_true, if_false, ↓reduceIte]
      all_goals (refine Finset.sum_congr rfl (fun l _ => ?_); ring)
    rw [e]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (coord_mem ε _))
  · have e : (fun k => coord ε (i, j, true) (k * a)) = ∑ l, toMK a l j • coord ε (i, l, true) := by
      funext k
      simp only [coord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toMK_mul, Matrix.mul_apply,
        if_true, ↓reduceIte]
      all_goals (refine Finset.sum_congr rfl (fun l _ => ?_); ring)
    rw [e]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (coord_mem ε _))
