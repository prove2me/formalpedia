-- Prove2me | solution 1 for GlobalTheory.KFourier.mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:03:44.831096+00:00
-- url     : https://prove2.me/submissions/7531e5e6-46cd-4b6f-bf24-e6af43db7c09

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
import Theorems.hex_ae.hex_13.Thm_GlobalTheory_KFourier_mono_append
import Theorems.hex_43.hex_ee.Thm_GlobalTheory_KFourier_polyV_eq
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
theorem solution {ε : Fin n → Bool} {a b : ℕ} {φ ψ : KG ε → ℂ} (hφ : φ ∈ polyV ε a) (hψ : ψ ∈ polyV ε b) :
    φ * ψ ∈ polyV ε (a + b) := by
  have key : polyV ε a * polyV ε b ≤ polyV ε (a + b) := by
    rw [polyV_eq, polyV_eq, polyV_eq, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨x, ⟨s, hs, rfl⟩, y, ⟨t, ht, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨s ++ t, by rw [List.length_append]; omega, (mono_append ε s t).symm⟩
  exact key (Submodule.mul_mem_mul hφ hψ)
