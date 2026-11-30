-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.teich_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:47.400139+00:00
-- url     : https://prove2.me/submissions/8480df8f-cc43-467d-a4df-c7c6bf3395d8

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_09.hex_3d.Thm_GlobalTheory_CompanionTheory_RootsLC_eq_of_idem
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution {ι : Type*} [Fintype ι] {e : ι → A.A} (he : OrthogonalIdempotents e) :
    WittVector.teichmuller l (∑ i, e i) = ∑ i, WittVector.teichmuller l (e i) := by
  have ho : OrthogonalIdempotents fun i => WittVector.teichmuller l (e i) :=
    ⟨fun i => by
      show _ * _ = _
      rw [← map_mul, he.idem i |>.eq],
     fun i j hij => by
      show _ * _ = _
      rw [← map_mul, he.ortho hij, WittVector.teichmuller_zero]⟩
  refine eq_of_idem A ?_ (ho.isIdempotentElem_sum) ?_
  · have := he.isIdempotentElem_sum (s := Finset.univ)
    show _ * _ = _
    rw [← map_mul, this.eq]
  · rw [WittVector.teichmuller_coeff_zero, ← WittVector.constantCoeff_apply, map_sum]
    simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
end GlobalTheory.CompanionTheory.RootsLC
