-- Prove2me | solution 1 for FD1D.FiniteLaw.oddSymmetry_mul_of_invariant_neg_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:34:55.929047+00:00
-- url     : https://prove2.me/submissions/78b27e99-96b8-42f0-9e85-addba54798e3

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.FiniteLaw
namespace FD1D.FiniteLaw
theorem _root_.solution
    {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (e : Equiv.Perm Ω)
    (hμ : FiniteKernel.LawInvariant μ e) (f g : Ω → ℝ)
    (hf : ∀ ω, f (e ω) = -f ω) (hg : ∀ ω, g (e ω) = g ω) :
    μ.OddSymmetry (fun ω => f ω * g ω) := by
  refine ⟨e, hμ, ?_⟩
  intro ω
  change f (e ω) * g (e ω) = -(f ω * g ω)
  rw [hf, hg]
  ring
end FD1D.FiniteLaw
