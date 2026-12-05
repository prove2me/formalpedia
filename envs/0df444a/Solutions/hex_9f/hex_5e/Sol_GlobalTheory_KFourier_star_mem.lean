-- Prove2me | solution 1 for GlobalTheory.KFourier.star_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:46.332394+00:00
-- url     : https://prove2.me/submissions/ef0da4db-c12d-436b-a93d-50b6ef893785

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
import Theorems.hex_66.hex_87.Thm_GlobalTheory_KFourier_mono_mem
import Theorems.hex_43.hex_ee.Thm_GlobalTheory_KFourier_polyV_eq
import Theorems.hex_4c.hex_f1.Thm_GlobalTheory_KFourier_star_mono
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
theorem solution {ε : Fin n → Bool} {d : ℕ} {φ : KG ε → ℂ} (h : φ ∈ polyV ε d) :
    (fun k => star (φ k)) ∈ polyV ε d := by
  rw [polyV_eq] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    show (fun k => star (mono ε s k)) ∈ polyV ε d
    have e : (fun k => star (mono ε s k)) = mono ε (s.map flipC) := funext (star_mono ε s)
    rw [e]
    exact mono_mem (by simpa using hs)
  | zero =>
    have e : (fun k => star ((0 : KG ε → ℂ) k)) = 0 := by
      funext k
      simp
    rw [e]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun k => star ((x + y) k)) = (fun k => star (x k)) + (fun k => star (y k)) := by
      funext k
      simp
    rw [e]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : (fun k => star ((c • x) k)) = star c • (fun k => star (x k)) := by
      funext k
      simp [star_mul']
    rw [e]
    exact Submodule.smul_mem _ _ hx
