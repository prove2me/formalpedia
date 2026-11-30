-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.macdonald_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:47.437051+00:00
-- url     : https://prove2.me/submissions/af8c1bb9-569e-4e9c-9abf-c2e4a04b5def

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_6a.hex_56.Thm_GroundTheory_Automorphic_Spherical_vPoly_ne_zero
import Theorems.hex_da.hex_93.Thm_GroundTheory_Automorphic_Spherical_vWeight_ne_zero
import Theorems.hex_9b.hex_a8.Thm_GroundTheory_Automorphic_Spherical_injective_qInv_pow
import Theorems.hex_04.hex_a5.Thm_GroundTheory_Automorphic_Spherical_macdonald_formula_hlR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) :
    zonalSpherical μ z (torusPow F n l) =
      halfModulus F l * (vWeight ((qF F : ℂ))⁻¹ l / vPoly n ((qF F : ℂ))⁻¹) *
        evalAt z (hallLittlewoodP ((qF F : ℂ))⁻¹ l) := by
  have h := macdonald_formula_hlR (μ := μ) z hl
  have hv := vPoly_ne_zero (injective_qInv_pow (F := F)) n
  have hw := vWeight_ne_zero (injective_qInv_pow (F := F)) l
  have h' : zonalSpherical μ z (torusPow F n l) =
      halfModulus F l * evalAt z (hlR ((qF F : ℂ))⁻¹ l) / vPoly n ((qF F : ℂ))⁻¹ := by
    rw [eq_div_iff hv, mul_comm, h]
  rw [hallLittlewoodP, map_smul, smul_eq_mul, h']
  generalize ((qF F : ℂ))⁻¹ = t at hv hw ⊢
  field_simp
end GroundTheory.Automorphic.Spherical
