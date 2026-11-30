-- Prove2me | solution 1 for GlobalTheory.ThetaLatIndex.relIndex_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:43.655531+00:00
-- url     : https://prove2.me/submissions/52c98880-6610-433d-a566-3e574fb43aca

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Theorems.hex_a4.hex_69.Thm_GlobalTheory_ThetaLatImage_pt_injective
import Theorems.hex_ed.hex_3a.Thm_GlobalTheory_ThetaLatImage_theta_lattice_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatIndex
open GlobalTheory.InertSign GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaLatIndex
theorem _root_.solution (hδ : δ ≠ 0) (L L₁ : Lat D N) (L' L₁' : Lat D N') :
    (La D (tor0 D cc δ) L L').relIndex (La D (tor0 D cc δ) L₁ L₁') =
      (RL D cc L L').toAddSubgroup.relIndex (RL D cc L₁ L₁').toAddSubgroup := by
  have e : ∀ (L : Lat D N) (L' : Lat D N'),
      La D (tor0 D cc δ) L L' = (RL D cc L L').toAddSubgroup.map (ptH D cc δ N N') := fun L L' => by
    ext x
    rw [(theta_lattice_image D cc δ hδ N N').2.1]
    exact exists_congr fun z => and_congr_right fun _ => eq_comm
  rw [e, e, AddSubgroup.relIndex_map_map_of_injective _ _ (pt_injective hδ)]
end GlobalTheory.ThetaLatIndex
