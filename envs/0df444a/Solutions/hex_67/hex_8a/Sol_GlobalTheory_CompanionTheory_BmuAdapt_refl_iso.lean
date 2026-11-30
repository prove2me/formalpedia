-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.refl_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:42.894694+00:00
-- url     : https://prove2.me/submissions/2f226177-3ccc-4ea5-9c61-1a1a1172715c

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_b0.hex_d6.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_left
import Theorems.hex_74.hex_13.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_left
import Theorems.hex_4e.hex_80.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_right
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_right
import Theorems.hex_1a.hex_6c.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_herm
import Theorems.hex_a9.hex_eb.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_herm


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
variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (v : ι → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hvv : herm H v v = c + star c) (x y : ι → ℂ) :
    herm H (x - (c⁻¹ * herm H x v) • v) (y - (c⁻¹ * herm H y v) • v) = herm H x y := by
  have hd : star c ≠ 0 := by simpa using hc
  simp only [herm_sub_left, herm_sub_right, herm_smul_left, herm_smul_right]
  rw [hvv, star_mul', star_herm hH, star_inv₀]
  generalize herm H x v = t
  generalize herm H v y = w
  generalize herm H x y = e
  generalize star c = d at hd ⊢
  field_simp
  ring
end GlobalTheory.CompanionTheory.BmuAdapt
