-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.continuous_cellG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:51.032795+00:00
-- url     : https://prove2.me/submissions/de66fea1-1e06-4db0-9bea-c78e159e28f0

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
import Theorems.hex_2a.hex_45.Thm_GlobalTheory_CompanionTheory_GJHaar_ch_g
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJTwo
theorem _root_.solution : Continuous (cellG : cellU F → GL (Fin 2) F) := by
  have he : Topology.IsEmbedding (GJHaar.ch : GL (Fin 2) F → Fin 2 × Fin 2 → F) :=
    (Measures.glChart F 2).isOpenEmbedding.isEmbedding
  rw [he.continuous_iff]
  have hy : Continuous fun p : cellU F => p.1.2.2 := continuous_subtype_val.snd.snd
  have hx : Continuous fun p : cellU F => p.1.2.1 := continuous_subtype_val.snd.fst
  have h0 : Continuous fun p : cellU F => p.1.1 0 := (continuous_apply 0).comp continuous_subtype_val.fst
  have h1 : Continuous fun p : cellU F => p.1.1 1 := (continuous_apply 1).comp continuous_subtype_val.fst
  have hc : (GJHaar.ch ∘ cellG : cellU F → _) = fun p =>
      GJHaar.ent p.1.1 (p.1.2.1 * p.1.1 1) (p.1.2.2 / p.1.1 1 + p.1.2.1 * p.1.1 0) := by
    funext p
    exact GJHaar.ch_g _ _ p.2.2
  rw [hc]
  refine continuous_pi fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j
  · exact (hy.div h1 fun p => p.2.2).add (hx.mul h0)
  · exact hx.mul h1
  · exact h0
  · exact h1
end GlobalTheory.CompanionTheory.GJTwo
