-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gXI_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:24.13476+00:00
-- url     : https://prove2.me/submissions/037f3985-f469-4c5f-b521-41dff5679e05

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Theorems.hex_b0.hex_71.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution (Vm : Matrix (Fin r) (Fin r) Tt.Om) (w : ℤ_[ℓ]ˣ) (j : ℤ) (v : Fin r → Tt.Xm) (t : Fin r) :
    ((Tt.gXI Vm w j v t : Tt.Xm) : Tt.Oi) = ∑ q, Tt.Vi Vm w j t q • Tt.g0 (v q : Tt.Oi) := by
  show ((matAct (Tt.Vi Vm w j) Tt.gX v t : Tt.Xm) : Tt.Oi) = _
  rw [matAct_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
  rfl
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
