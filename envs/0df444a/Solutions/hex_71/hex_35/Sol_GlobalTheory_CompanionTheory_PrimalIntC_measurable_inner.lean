-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.measurable_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:24.528771+00:00
-- url     : https://prove2.me/submissions/13b69dde-6fd1-43d4-9d4a-aea744c3b8b0

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_b5.hex_ac.Thm_GlobalTheory_CompanionTheory_PrimalIntC_continuous_psiC
import Theorems.hex_1f.hex_7b.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_ph
import Theorems.hex_35.hex_43.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_row
import Theorems.hex_c1.hex_b0.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_innQ
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_integral_snd
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution {P : Type*} [MeasurableSpace P] (Ψ : Sw) (H : P → M22)
    (g : P → Matrix (Fin 2) (Fin 2) ℂ) (hH : Measurable H)
    (hg : ∀ i j, Measurable fun p => g p i j) (m : ℤ) :
    Measurable fun p : P => ∫ t : ℂ, ph m t * ∫ y : ℂ,
      innQ Ψ 1 (H p) 1 (Matrix.vecMul ![t, t * y] (g p)) * psiC (-y) := by
  have hp : Measurable fun r : (P × ℂ) × ℂ => r.1.1 := measurable_fst.comp measurable_fst
  have ht : Measurable fun r : (P × ℂ) × ℂ => r.1.2 := measurable_snd.comp measurable_fst
  have hV := measurable_row (fun r : (P × ℂ) × ℂ => r.1.2) (fun r => r.2)
    (fun r => g r.1.1) ht measurable_snd fun i j => (hg i j).comp hp
  have h1 := measurable_innQ Ψ (fun r : (P × ℂ) × ℂ => H r.1.1) _ (hH.comp hp) hV
  have hy2 : Measurable fun r : (P × ℂ) × ℂ => psiC (-r.2) :=
    continuous_psiC.measurable.comp measurable_snd.neg
  have h2 : Measurable fun r : (P × ℂ) × ℂ => innQ Ψ 1 (H r.1.1) 1
      (Matrix.vecMul ![r.1.2, r.1.2 * r.2] (g r.1.1)) * psiC (-r.2) := h1.mul hy2
  have h3 := measurable_integral_snd
    (fun (r : P × ℂ) (y : ℂ) => innQ Ψ 1 (H r.1) 1 (Matrix.vecMul ![r.2, r.2 * y] (g r.1)) * psiC (-y)) h2
  have hph : Measurable fun r : P × ℂ => ph m r.2 := (measurable_ph m).comp measurable_snd
  have h4 : Measurable fun r : P × ℂ => ph m r.2 * ∫ y : ℂ, innQ Ψ 1 (H r.1) 1
      (Matrix.vecMul ![r.2, r.2 * y] (g r.1)) * psiC (-y) := hph.mul h3
  exact measurable_integral_snd
    (fun (p : P) (t : ℂ) => ph m t * ∫ y : ℂ, innQ Ψ 1 (H p) 1
      (Matrix.vecMul ![t, t * y] (g p)) * psiC (-y)) h4
end GlobalTheory.CompanionTheory.PrimalIntC
