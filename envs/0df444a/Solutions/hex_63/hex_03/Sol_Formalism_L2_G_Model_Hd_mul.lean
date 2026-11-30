-- Prove2me | solution 1 for Formalism.L2.G.Model.Hd_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:53:00.361453+00:00
-- url     : https://prove2.me/submissions/dc750158-8185-4d5a-b2e2-cb0a0ba383aa

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {R : Type} [CommRing R] {k a b : ℕ} {P Q : MvPolynomial (Fin k) R} (hP : P ∈ Hd R k a)
    (hQ : Q ∈ Hd R k b) : P * Q ∈ Hd R k (a + b)  := by
  unfold Hd at hP hQ ⊢
  rw [mem_restrictSupport_iff] at hP hQ ⊢
  intro μ hμ
  classical
  have := MvPolynomial.support_mul P Q hμ
  rw [Finset.mem_add] at this
  obtain ⟨x, hx, y, hy, rfl⟩ := this
  have h1 : ∑ c, x c = a := hP hx
  have h2 : ∑ c, y c = b := hQ hy
  show ∑ c, (x + y) c = a + b
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1, h2]

