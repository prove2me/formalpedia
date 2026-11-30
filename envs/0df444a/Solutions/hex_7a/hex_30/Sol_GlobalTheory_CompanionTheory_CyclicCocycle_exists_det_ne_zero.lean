-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.exists_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:20.266674+00:00
-- url     : https://prove2.me/submissions/958316aa-f5b7-468d-94e8-0fe803dc188a

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution {k E : Type*} [Field k] [Field E] [Algebra k E] [Infinite k]
    {m n : ℕ} (y : Fin m → Matrix (Fin n) (Fin n) E) (a : Fin m → E)
    (h : (∑ j, a j • y j).det ≠ 0) :
    ∃ t : Fin m → k, (∑ j, algebraMap k E (t j) • y j).det ≠ 0 := by
  classical
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) E) :=
    ∑ j, (MvPolynomial.X j : MvPolynomial (Fin m) E) • (y j).map MvPolynomial.C
  have hev : ∀ v : Fin m → E, MvPolynomial.eval v A.det = (∑ j, v j • y j).det := by
    intro v
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp [A, Matrix.sum_apply]
  by_contra hcon
  push Not at hcon
  have hzero : A.det = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap k E)) (fun _ => ?_)
      (fun v hv => ?_)
    · exact Set.infinite_range_of_injective (algebraMap k E).injective
    · have hv' : ∀ i, ∃ t : k, algebraMap k E t = v i := fun i => hv i (Set.mem_univ i)
      choose t ht using hv'
      rw [hev, map_zero]
      have := hcon t
      simpa [ht] using this
  exact h (by rw [← hev, hzero, map_zero])
end GlobalTheory.CompanionTheory.CyclicCocycle
