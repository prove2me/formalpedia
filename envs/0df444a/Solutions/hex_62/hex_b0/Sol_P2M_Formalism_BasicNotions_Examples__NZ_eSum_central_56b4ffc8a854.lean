-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eSum_central_56b4ffc8a854
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T00:51:06.313231+00:00
-- url     : https://prove2.me/submissions/cd6597e8-6bdc-4613-bbfc-145b9437343c

import Mathlib
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Theorems.hex_39.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tens_central_cbb464e8d5bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open MonoidAlgebra
variable {k : Type} [Field k] {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
variable {L : I → Type} [∀ i, Fintype (L i)] [DecidableEq I] (E : ∀ i, L i → MonoidAlgebra k (G i))
  (S : (∀ i, L i) → Prop)
variable (hidem : ∀ i l, E i l * E i l = E i l) (hcen : ∀ i l a, E i l * a = a * E i l)
  (horth : ∀ i l l', l ≠ l' → E i l * E i l' = 0)
include hcen
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (a : MonoidAlgebra k (∀ i, G i)) : eSum E S * a = a * eSum E S := by
  classical
  unfold eSum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · exact tens_central _ (fun i => hcen i _) a
  · simp
end Formalism.BasicNotions.Examples₂.NZ
