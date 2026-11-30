-- Prove2me | solution 1 for GlobalTheory.CentValHom.centralizer_valHom_bounded_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:17.872527+00:00
-- url     : https://prove2.me/submissions/1b96e69f-21b7-418d-9dfd-eea8bb5378b0

import Mathlib
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
import Theorems.hex_c3.hex_a0.Thm_GlobalTheory_CentValHom_exists_valHom_bounded_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped Classical
open GlobalTheory GlobalTheory.CentValHom
namespace GlobalTheory.CentValHom
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L →
    ∀ (n : ℕ) (N : GL (Fin n) L), N.val.charpoly.Separable →
    ∃ (v : Subgroup.centralizer {N} →* Multiplicative (Fin n → ℤ)) (c : ℝ),
      ∀ z : Subgroup.centralizer {N}, v z = 1 → ∀ i j,
        ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c :=
  fun p _ L hL n N hsep => exists_valHom_bounded_ker p L hL n N hsep
end GlobalTheory.CentValHom
