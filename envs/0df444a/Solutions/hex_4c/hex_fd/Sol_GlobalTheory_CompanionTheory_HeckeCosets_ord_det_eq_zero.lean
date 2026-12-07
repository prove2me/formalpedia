-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.ord_det_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:59.192047+00:00
-- url     : https://prove2.me/submissions/e11e81d0-9060-439e-9634-f293df48daf0

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_CompanionTheory_HeckeCosets_mem_integer_iff
import Theorems.hex_b0.hex_5c.Thm_P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_one__bc7a77df5b43
import Theorems.hex_95.hex_f8.Thm_GlobalTheory_CompanionTheory_HeckeCosets_det_mem
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {y : GL (Fin 2) F} (hy : y ∈ integralGL F 2) :
    ord (y : Matrix (Fin 2) (Fin 2) F).det = 0 := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff F 2).1 hy
  have hm : (y : Matrix (Fin 2) (Fin 2) F).det * ((y⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have n1 := left_ne_zero_of_mul_eq_one hm
  have n2 := right_ne_zero_of_mul_eq_one hm
  have o1 := (mem_integer_iff n1).1 (det_mem h1)
  have o2 := (mem_integer_iff n2).1 (det_mem h2)
  have o3 := ord_mul n1 n2
  rw [hm, ord_one'] at o3
  omega
end GlobalTheory.CompanionTheory.HeckeCosets
