-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.intP_Hk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:31:18.061568+00:00
-- url     : https://prove2.me/submissions/705904fc-75a8-4e2b-8550-5ba19c14cc98

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_a8.hex_54.Thm_PositivityTheory_KB_JoinReconstruction_mn_map
import Theorems.hex_17.hex_af.Thm_PositivityTheory_KB_JoinReconstruction_mn_integral
import Theorems.hex_08.hex_40.Thm_PositivityTheory_KB_JoinReconstruction_pb_contOn
import Theorems.hex_7a.hex_78.Thm_PositivityTheory_KB_JoinReconstruction_intS_eq
import Theorems.hex_6f.hex_a9.Thm_PositivityTheory_KB_JoinReconstruction_intP_integ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
set_option maxHeartbeats 1000000
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hω : ContinuousOn ω (Pos L N))
    (y : Fin (k + 1) → Pos L N) :
    intP (Hk q ω) y = mn (Sg q) fun c => intP (pb (toP L N (q * toK L N (Quotient.out c))) ω) y := by
  have key : ∀ (h : HS L N) (v : Fin k → HS L N),
      Hk q ω h v = mn (Sg q) fun c => pb (toP L N (q * toK L N (Quotient.out c))) ω h v := fun h v =>
    mn_map (Sg q)
      ({ toFun := fun f : HS L N [⋀^Fin k]→L[ℝ] ℝ => f v
         map_add' := fun _ _ => by simp
         map_smul' := fun _ _ => by simp } : (HS L N [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) _
  simp only [intP, intS_eq, key]
  exact mn_integral (Sg q) _ fun c => intP_integ (pb_contOn _ hω) y
end PositivityTheory.KB.JoinReconstruction
