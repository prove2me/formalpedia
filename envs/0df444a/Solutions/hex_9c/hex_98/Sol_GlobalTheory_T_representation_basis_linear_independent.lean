-- Prove2me | solution 1 for GlobalTheory.T.representation_basis_linear_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:45:32.216838+00:00
-- url     : https://prove2.me/submissions/fa4b6e4b-d41f-4837-af16-c51c5b9e9096

import Mathlib
import Definitions.hex_2f.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RepresentationBasisLinearIndependent
import Definitions.hex_3e.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RepresentationBasisLinearIndependentStatement
import Theorems.hex_ab.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_free_of_free_over_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (R k : Type) [CommRing R] [IsLocalRing R] [Field k] (f : R →+* k) [IsLocalHom f] (n : Type) [Fintype n] [DecidableEq n] (r : ℕ) (ρ : 𝓞 E →+* Matrix n n R), (∃ x : Fin r → n → k, LinearIndependent k (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ((ρ (RingOfIntegers.basis E q.2)).map f).mulVec (x q.1)) ∧ Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ((ρ (RingOfIntegers.basis E q.2)).map f).mulVec (x q.1)) = ⊤) → ∃ x : Fin r → n → R, LinearIndependent R (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => (ρ (RingOfIntegers.basis E q.2)).mulVec (x q.1)) ∧ Submodule.span R (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => (ρ (RingOfIntegers.basis E q.2)).mulVec (x q.1)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.free_of_free_over_field | exact GlobalTheory.CompanionTheory.Ar.Flat.free_of_free_over_field | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.free_of_free_over_field <;> assumption)
end _root_.GlobalTheory.T
