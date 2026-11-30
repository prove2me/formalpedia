-- Prove2me | solution 1 for GlobalTheory.ThetaLatIndex.relIndex_Iid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:42.493258+00:00
-- url     : https://prove2.me/submissions/88aceb4b-24a4-43cc-8bf7-38d2d742ae49

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Theorems.hex_75.hex_b7.Thm_GlobalTheory_ThetaLatIndex_relIndex_mulL
import Theorems.hex_75.hex_40.Thm_GlobalTheory_IdealGenerator_Iid_ne_bot
import Theorems.hex_43.hex_08.Thm_GlobalTheory_IdealGenerator_isFractional_Iid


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
theorem _root_.solution (hcc : cc ≠ ⊥) {L : Lat D N} {n : ℤ} (hn : n ≠ 0) (h : ∀ x ∈ stdL D N, n • x ∈ L) :
    (mulL (Iid D cc) L).toAddSubgroup.relIndex (mulL (Iid D cc) (stdL D N)).toAddSubgroup = idx D L :=
  relIndex_mulL (⟨Iid D cc, IdealGenerator.isFractional_Iid D cc⟩ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
    (fun h => IdealGenerator.Iid_ne_bot D cc hcc (FractionalIdeal.coeToSubmodule_eq_bot.2 h))
    (n := (n : 𝓞 D.host.E)) (Int.cast_ne_zero.2 hn) L (stdL D N)
    fun x hx => by rw [Int.cast_smul_eq_zsmul]; exact h x hx
end GlobalTheory.ThetaLatIndex
