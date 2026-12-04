-- Prove2me | solution 1 for GlobalTheory.TameCoupledEx.ne_zero_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:54.86488+00:00
-- url     : https://prove2.me/submissions/ddbe3b0b-b47f-452b-afd2-80b371a1f894

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_af.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubOneLtOfRed
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.TameCoupledEx
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [CharZero Ω]
omit [NumberField E]
namespace GlobalTheory.TameCoupledEx
theorem _root_.solution {g N : ℕ} (hgp : g.Prime) (hN : 0 < N) {y : Ω} (hy : y ^ N = ((g : ℕ) : Ω)) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow hN.ne'] at hy
  exact (Nat.cast_ne_zero.2 hgp.ne_zero : ((g : ℕ) : Ω) ≠ 0) hy.symm
end GlobalTheory.TameCoupledEx
