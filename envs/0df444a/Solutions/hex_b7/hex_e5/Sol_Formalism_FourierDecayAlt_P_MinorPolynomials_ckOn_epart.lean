-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MinorPolynomials.ckOn_epart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:08:38.707751+00:00
-- url     : https://prove2.me/submissions/d3dabfdb-e0dd-4466-b8f4-17a0961a9727

import Definitions.hex_ac.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenBigCellSet
import Definitions.hex_c5.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemStepsFull
import Theorems.hex_9b.hex_03.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_ckOn_mul
import Theorems.hex_d2.hex_30.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_ckOn_Rw_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MinorPolynomials
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.MinorPolynomials
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {nf : ℕ} (fib : Fin nf → Mat k r → C6.EndH Wp Wq)
    (hfib : ∀ j, CkOn ⊤ (GPos D) (fib j)) :
    ∀ es : List (Fin nf × List (Mat k r)), (∀ e ∈ es, ∀ Y ∈ e.2, inLie k r Y) → CkOn ⊤ (GPos D) (C6.Epart fib es) := by
  intro es
  induction es with
  | nil =>
    intro _ g₀ _
    refine ⟨univ, fun _ => 1, isOpen_univ, mem_univ _, contDiffOn_const, ?_⟩
    intro g _ _
    simp [C6.Epart]
  | cons e es ih =>
    intro hes
    have h1 := ckOn_Rw_top (hfib e.1) (hes e (by simp))
    have h2 := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    exact ckOn_mul h1 h2
end Formalism.FourierDecayAlt.P.MinorPolynomials
