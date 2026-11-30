-- Prove2me | solution 1 for P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:36.111524+00:00
-- url     : https://prove2.me/submissions/e6c25ac1-bc49-4791-a6c1-8ac47563966e

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_41.hex_eb.Thm_GlobalTheory_Cris_SmallDescent_exists_uniform
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution {T : Thick κ s} {ι : Type} [Finite ι] (x n : ι → T.B)
    (h : ∀ i (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ (x i)) → a.φ (n i) = 0) :
    ∃ M : ℕ, ∀ i, x i ^ M * n i = 0 :=
  exists_uniform (fun i M ↦ x i ^ M * n i = 0)
    (fun i M k e ↦ by rw [add_comm, pow_add, mul_assoc, e, mul_zero])
    fun i ↦ exists_pow_mul_eq_zero _ _ (h i)
end GlobalTheory.Cris.SmallDescent
