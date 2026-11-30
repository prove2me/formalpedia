-- Prove2me | solution 1 for UpperTheory.Et.noethSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:05.950748+00:00
-- url     : https://prove2.me/submissions/93b691ea-9cce-463e-aa29-e65c65a83088

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZariskiNoetherianInduction
import Definitions.hex_4f.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NoethSp
import Theorems.hex_bc.hex_df.Thm_UpperTheory_Reformulated_B_ZariskiNoetherianInduction_noetherian_induction_zariski


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace PrimeSpectrum
namespace UpperTheory.Et
theorem _root_.solution :
    ∀ (k : Type) [Field k] (n : ℕ) (P : Set (Fin n → k) → Prop), P ∅ → (∀ s t, s ⊆ t → P t → P s) → (∀ s t, P s → P t → P (s ∪ t)) → (∀ I : Ideal (MvPolynomial (Fin n) k), I.IsPrime → ∃ g, g ∉ I ∧ P ({c | ∀ p ∈ I, MvPolynomial.eval c p = 0} ∩ {c | MvPolynomial.eval c g ≠ 0})) → P Set.univ :=
  _root_.UpperTheory.Reformulated.B.ZariskiNoetherianInduction.noetherian_induction_zariski
end UpperTheory.Et
