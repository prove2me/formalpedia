-- Prove2me | solution 1 for GlobalTheory.IsLatticeEmb.matrix_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:55:45.796426+00:00
-- url     : https://prove2.me/submissions/2eaacafb-10e2-4c60-9c78-5024066bce95

import Mathlib
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_Imports
import Definitions.hex_18.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_ExistsZsmulMemOfIsLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open NumberField Matrix
open ReciprocityTheory.MultiplicativeHeights (IsLattice)
open scoped TensorProduct nonZeroDivisors
variable {r : ℕ}
variable {K : Type} [Field K] [NumberField K]
variable {M M' : Type} [AddCommGroup M] [Module (𝓞 K) M] [AddCommGroup M'] [Module (𝓞 K) M']
open GlobalTheory.IsLatticeEmb
variable {φ : M →ₗ[𝓞 K] (Fin r → K)}
namespace GlobalTheory.IsLatticeEmb
theorem _root_.solution {s : ℕ} (h : IsLatticeEmb φ) {A A' : Matrix (Fin s) (Fin r) K}
    (hA : ∀ x, A *ᵥ φ x = A' *ᵥ φ x) : A = A' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨n, hn, x, hx⟩ := h.exists_zsmul (Pi.single i 1)
  have := hA x
  rw [hx, mulVec_smul, mulVec_smul] at this
  exact smul_right_injective _ hn this
end GlobalTheory.IsLatticeEmb
