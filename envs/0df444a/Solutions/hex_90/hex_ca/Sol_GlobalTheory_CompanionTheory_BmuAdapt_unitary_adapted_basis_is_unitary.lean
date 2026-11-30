-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.unitary_adapted_basis_is_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:10:54.439054+00:00
-- url     : https://prove2.me/submissions/54f5878e-dfc1-471d-83f2-9ba76bf1a0c1

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_39.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_add_left
import Theorems.hex_b0.hex_d6.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_left
import Theorems.hex_74.hex_13.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_left
import Theorems.hex_11.hex_2b.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_add_right
import Theorems.hex_4e.hex_80.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_right
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_right
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_inv_sqrt_two_bis
import Theorems.hex_63.hex_46.Thm_GlobalTheory_CompanionTheory_BmuAdapt_inv_sqrt_two_mul_self_bis
import Theorems.hex_59.hex_1e.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_bvec
import Theorems.hex_fa.hex_94.Thm_GlobalTheory_CompanionTheory_BmuAdapt_unitary_adapted_basis_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : (G0 k r)ᴴ * G0 k r = 1 := by
  have : (G0 k r)ᴴ * G0 k r = (G0 k r)ᴴ * 1 * G0 k r := by rw [Matrix.mul_one]
  rw [this]
  ext i j
  rw [unitary_adapted_basis_entry]
  have hs := inv_sqrt_two_mul_self_bis
  unfold col
  split_ifs <;>
    simp only [herm_smul_left, herm_smul_right, herm_add_left, herm_add_right, herm_sub_left, herm_sub_right,
      herm_bvec, star_inv_sqrt_two_bis, Matrix.one_apply, Fin.ext_iff, wI, Fin.val_zero, Fin.val_last] <;>
    split_ifs <;>
    first
      | (exfalso; omega)
      | linear_combination 2 * hs
      | ring
end GlobalTheory.CompanionTheory.BmuAdapt
