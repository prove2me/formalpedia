-- Prove2me | solution 1 for GlobalTheory.Published.DiscreteBranchingUpq.occ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:51.346215+00:00
-- url     : https://prove2.me/submissions/2b590471-2fad-4027-892b-0cfa2005ba24

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published
open GlobalTheory.SepReal
namespace GlobalTheory.Published
namespace DiscreteBranchingUpq
theorem _root_.solution (h : DiscreteBranchingUpq) :
    ∀ (n : ℕ) (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool) (mu : Fin n → ℝ),
    1 ≤ n → Signs e ε ε' → IsHCParam lam → IsHCParam mu → Interlaced ε lam ε' mu →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H')), IsDS ε lam π → IsDS ε' mu σ → ∃ j P, IsProj e ε' π σ j P :=
  fun n e ε lam ε' mu hn hs hl hm hI H H' _ _ _ _ π σ hp hσ =>
    ((h n e ε lam ε' hn hs hl H H' π σ hp).1 mu hm hσ).1 hI
end DiscreteBranchingUpq
end GlobalTheory.Published
