-- Prove2me | solution 1 for GlobalTheory.T.full_lattice_contains_scaled_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:24:18.349671+00:00
-- url     : https://prove2.me/submissions/042719e3-cedc-48f2-abfd-75dd2723e146

import Mathlib
import Definitions.hex_e3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasis
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_LatNat_exists_natMul_single_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (L : Submodule (𝓞 K) (Fin g → K)), Full L → ∃ D : ℕ, 0 < D ∧ ∀ k : Fin g, (D : K) • (Pi.single k 1 : Fin g → K) ∈ L := by
  first | exact @GlobalTheory.LatNat.exists_natMul_single_mem | exact GlobalTheory.LatNat.exists_natMul_single_mem | (intros; apply GlobalTheory.LatNat.exists_natMul_single_mem <;> assumption)
end _root_.GlobalTheory.T
