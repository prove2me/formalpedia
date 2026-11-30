-- Prove2me | solution 1 for GlobalTheory.ThetaLatIndex.span_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:23:44.262932+00:00
-- url     : https://prove2.me/submissions/9e7676b7-0c14-4fbc-bacd-c395a04be4bf

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
theorem _root_.solution (L : Lat D N) : Submodule.span (𝓞 D.host.E)
    {v | ∃ t ∈ Iid D cc, ∃ y ∈ L, v = t • fun j => D.host.conj (y j)} = mulL (Iid D cc) (cjL L) := by
  unfold mulL
  congr 1
  ext v
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    exact ⟨t, ht, cj D N y, by change cj D N (cj D N y) ∈ L; rwa [cj_cj], rfl⟩
  · rintro ⟨t, ht, y, hy, rfl⟩
    exact ⟨t, ht, cj D N y, hy, congrArg _ (cj_cj y).symm⟩
end GlobalTheory.ThetaLatIndex
