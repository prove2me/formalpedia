-- Prove2me | solution 2 for GlobalTheory.T.hermitian_vector_eigen_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:33.705161+00:00
-- url     : https://prove2.me/submissions/2a2649c1-d723-4bb8-8ee4-142dc3a50c65

import Mathlib
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianVectorEigenDecomposition
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_85.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianVectorEigenDecompositionStatement
import Theorems.hex_20.hex_01.Thm_GlobalTheory_hyperbolic_pair_of_cartan_isotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ), Mᴴ = M → IsCartan M θ → x ≠ 0 →
    x ⬝ᵥ M *ᵥ star x = 0 →
    ∃ (e f : Fin n → ℂ) (k : ℂ), k ≠ 0 ∧ x = k • (e + f) ∧ θ *ᵥ x = k • (e - f) ∧ θ *ᵥ e = e ∧ θ *ᵥ f = -f ∧
      e ⬝ᵥ M *ᵥ star e = 1 ∧ f ⬝ᵥ M *ᵥ star f = -1 ∧ e ⬝ᵥ M *ᵥ star f = 0 ∧ f ⬝ᵥ M *ᵥ star e = 0 ∧
      ∀ u : Fin n → ℂ, u ⬝ᵥ M *ᵥ star x = 0 → u ⬝ᵥ M *ᵥ star (θ *ᵥ x) = 0 →
        u ⬝ᵥ M *ᵥ star e = 0 ∧ u ⬝ᵥ M *ᵥ star f = 0 ∧ e ⬝ᵥ M *ᵥ star u = 0 ∧ f ⬝ᵥ M *ᵥ star u = 0 := by
  first | exact @GlobalTheory.hyperbolic_pair_of_cartan_isotropic | exact GlobalTheory.hyperbolic_pair_of_cartan_isotropic | (intros; apply GlobalTheory.hyperbolic_pair_of_cartan_isotropic <;> assumption)
end _root_.GlobalTheory.T
