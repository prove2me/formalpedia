-- Prove2me | solution 1 for Formalism.L2.G.Model.lin_Hd
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:53:00.91276+00:00
-- url     : https://prove2.me/submissions/714c3d30-f577-4162-9fcf-0c529aea419a

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
theorem _root_.solution {R : Type} [CommRing R] {k d : ℕ} (M : Matrix (Fin k) (Fin k) R)
    (P : MvPolynomial (Fin k) R) (hP : P ∈ Hd R k d) : lin M P ∈ Hd R k d  := by
  have conv : ∀ (Q : MvPolynomial (Fin k) R), Q ∈ Hd R k d ↔ Q.IsHomogeneous d := by
    intro Q
    unfold Hd
    rw [mem_restrictSupport_iff]
    have hw : ∀ μ : Fin k →₀ ℕ, Finsupp.weight (1 : Fin k → ℕ) μ = ∑ c, μ c := by
      intro μ
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp
      · simp
    constructor
    · intro h μ hμ
      rw [hw]
      exact h (mem_support_iff.mpr hμ)
    · intro h μ hμ
      have := h (mem_support_iff.mp hμ)
      rw [hw] at this
      exact this
  rw [conv] at hP ⊢
  have hlin : ∀ c : Fin k, (∑ b, C (M c b) * X b : MvPolynomial (Fin k) R).IsHomogeneous 1 := by
    intro c
    refine IsHomogeneous.sum _ _ _ (fun b _ => ?_)
    exact (isHomogeneous_X R b).C_mul (M c b)
  have := hP.aeval (n := 1) (fun c => ∑ b, C (M c b) * X b) hlin
  simpa [lin] using this

