-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_weyl_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:38:09.631912+00:00
-- url     : https://prove2.me/submissions/b9bbdeb5-2db7-4137-a846-27de51b722d4

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_e5.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_applyWord_gen
import Theorems.hex_4b.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_applyWord_smul_gen
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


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
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [Infinite R] {n : ℕ} (lam σ : Fin n → ℕ) (hσ : Antitone σ)
    (io : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hio2 : RowNat R σ io)
    (hio3 : HwVal R lam σ io)
    (w : List (Fin n × Fin n × ℕ)) (hwd : applyWord R w (hw R le_rfl σ) ∈ dualWeyl R n n σ) :
    io ⟨_, hwd⟩ = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ lam) (fun i => (σ i : ℤ)) : ℤ) : R) •
      applyWord R (liftWord w) (Formalism.BranchingDeterminantCap.xiB R lam σ) := by
  have hhw : hw R le_rfl σ ∈ dualWeyl R n n σ :=
    Formalism.GradedWeylDivisibility.weylLeDual R n n le_rfl _ hσ (Submodule.subset_span ⟨[], rfl⟩)
  rw [io_applyWord_gen R σ io hio2 w ⟨_, hhw⟩ hwd, hio3 ⟨_, hhw⟩ rfl, applyWord_smul_gen]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
