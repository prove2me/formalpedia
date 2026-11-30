-- Prove2me | solution 1 for GroundTheory.Global.exists_map_eq_of_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:48.926221+00:00
-- url     : https://prove2.me/submissions/08221bb4-2358-4cf5-b66c-ed96d570c4ad

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
omit [IsAlgClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution {S : Finset Ω} {p : Polynomial Ω} (hp : p.coeffs ⊆ S) :
    ∃ p₁ : Polynomial (IntermediateField.adjoin F (S : Set Ω)),
      p₁.map (algebraMap (IntermediateField.adjoin F (S : Set Ω)) Ω) = p := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro n
  by_cases hn : p.coeff n = 0
  · exact ⟨0, by rw [hn, map_zero]⟩
  · exact ⟨⟨p.coeff n, IntermediateField.subset_adjoin F _ (hp (coeff_mem_coeffs hn))⟩, rfl⟩
end GroundTheory.Global
