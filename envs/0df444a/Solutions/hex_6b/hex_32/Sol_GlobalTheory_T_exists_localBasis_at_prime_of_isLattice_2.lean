-- Prove2me | solution 2 for GlobalTheory.T.exists_localBasis_at_prime_of_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:42:34.509605+00:00
-- url     : https://prove2.me/submissions/5a59fc00-b4d6-4e05-83a4-f1046b7d8d50

import Mathlib
import Definitions.hex_d8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLattice
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLatticeStatement
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_exists_local_basis_of_isLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), L.IsLattice E → ∃ X : Matrix (Fin n) (Fin n) E, IsUnit X.det ∧ (∀ j, (fun i => X i j) ∈ L) ∧ ∀ x ∈ L, ∀ i, w.valuation E ((X⁻¹ *ᵥ x) i) ≤ 1 := by
  first | exact @GlobalTheory.exists_local_basis_of_isLattice | exact GlobalTheory.exists_local_basis_of_isLattice | (intros; apply GlobalTheory.exists_local_basis_of_isLattice <;> assumption)
end _root_.GlobalTheory.T
