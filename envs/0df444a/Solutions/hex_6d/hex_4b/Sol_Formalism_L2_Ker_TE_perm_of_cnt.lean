-- Prove2me | solution 1 for Formalism.L2.Ker.TE.perm_of_cnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:09.476361+00:00
-- url     : https://prove2.me/submissions/29b91487-2833-4ae9-be6e-30fba2a9c3d8

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker.TE
theorem _root_.solution {κ : Type} [DecidableEq κ] {k : ℕ} (f l : Fin k → κ)
    (h : ∀ i, (Finset.univ.filter fun j => f j = i).card = (Finset.univ.filter fun j => l j = i).card) :
    ∃ σ : Equiv.Perm (Fin k), f = l ∘ σ := by
  have e : ∀ c, {a // f a = c} ≃ {b // l b = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext a
  exact (Equiv.ofFiberEquiv_map e a).symm
end Formalism.L2.Ker.TE
