-- Prove2me | solution 1 for GlobalTheory.AdeleFree.rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:30:46.661573+00:00
-- url     : https://prove2.me/submissions/925dcbf5-dc52-4506-871f-c4453a73603c

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_c6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSumIntegralBasis
import Definitions.hex_f0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordDivisible
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasis
import Theorems.hex_7e.hex_ac.Thm_GlobalTheory_AdeleFree_den_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.AdeleFree
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdeleFree
theorem _root_.solution (φ : ℚ →+* A) (Z : Subring A) (q : ℚ) : φ q ∈ ratSpan Z :=
  ⟨q.den, q.den_pos, by rw [den_mul]; exact intCast_mem _ _⟩
end GlobalTheory.AdeleFree
