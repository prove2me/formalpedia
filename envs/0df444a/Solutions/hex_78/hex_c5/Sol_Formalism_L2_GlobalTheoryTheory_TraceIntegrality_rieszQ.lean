-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rieszQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:09.100429+00:00
-- url     : https://prove2.me/submissions/a19e2926-ca11-4215-8c89-8c6f26542735

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Theorems.hex_f9.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockQ_comm
import Theorems.hex_df.hex_a7.Thm_Formalism_GradedWeylDivisibility_fockQBilin
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {κ : Type} (V : Submodule ℚ (MvPolynomial κ ℚ)) [FiniteDimensional ℚ V] (φ : V →ₗ[ℚ] ℚ) :
    ∃ p ∈ V, ∀ v : V, fockQ p (v : MvPolynomial κ ℚ) = φ v := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V :=
    { toFun := fun x => (fockQLin (x : MvPolynomial κ ℚ)).comp V.subtype
      map_add' := by
        intro x y
        ext v
        show fockQ (v : MvPolynomial κ ℚ) ((x : MvPolynomial κ ℚ) + y) = fockQ (v : MvPolynomial κ ℚ) x + fockQ (v : MvPolynomial κ ℚ) y
        rw [fockQ_comm, (Formalism.GradedWeylDivisibility.fockQBilin κ _ _ _ 0).1, fockQ_comm, fockQ_comm (y : MvPolynomial κ ℚ)]
      map_smul' := by
        intro c x
        ext v
        show fockQ (v : MvPolynomial κ ℚ) (c • (x : MvPolynomial κ ℚ)) = c * fockQ (v : MvPolynomial κ ℚ) x
        rw [fockQ_comm, (Formalism.GradedWeylDivisibility.fockQBilin κ _ 0 _ c).2, fockQ_comm] }
  have hB : ∀ x v : V, B x v = fockQ (v : MvPolynomial κ ℚ) (x : MvPolynomial κ ℚ) := fun _ _ => rfl
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hne' : (x : MvPolynomial κ ℚ) ≠ 0 := fun h => hne (Subtype.ext h)
    have hpos := (Formalism.GradedWeylDivisibility.fockQPos κ (x : MvPolynomial κ ℚ) x).2 hne'
    have : B x x = 0 := by rw [hx]; rfl
    rw [hB] at this
    exact hpos.ne' this
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun v => ?_⟩
  rw [← hp, hB, fockQ_comm]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
