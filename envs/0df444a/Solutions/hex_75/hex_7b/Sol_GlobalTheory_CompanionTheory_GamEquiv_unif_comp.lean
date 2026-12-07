-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.unif_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:10.231048+00:00
-- url     : https://prove2.me/submissions/04710811-2d97-4a43-9671-9a8ca12f4605

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_fb.hex_3e.Thm_GlobalTheory_CompanionTheory_GamEquiv_ord_map
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e0.hex_86.Thm_GroundTheory_LocalField_isUnramifiedChar_iff
import Theorems.hex_43.hex_46.Thm_GroundTheory_LocalField_ord_units_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable (φ : F ≃+* F') (h1 : Continuous φ) (h2 : Continuous φ.symm)
include h1 h2
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution {μ : F'ˣ →* ℂˣ} (hμ : IsUnramifiedChar μ) :
    (μ.comp (um φ)) (unifUnit F) = μ (unifUnit F') := by
  have hord : ord (((um φ (unifUnit F)) * (unifUnit F')⁻¹ : F'ˣ) : F') = 0 := by
    rw [ord_units_mul, ord_units_inv, ord_unifUnit]
    have : ord ((um φ (unifUnit F) : F'ˣ) : F') = ord (φ (unifUnit F : F)) := rfl
    rw [this, ord_map φ h1 h2 (unifUnit F).ne_zero, ord_unifUnit]
    ring
  have := isUnramifiedChar_iff.mp hμ _ hord
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  exact this
end GlobalTheory.CompanionTheory.GamEquiv
