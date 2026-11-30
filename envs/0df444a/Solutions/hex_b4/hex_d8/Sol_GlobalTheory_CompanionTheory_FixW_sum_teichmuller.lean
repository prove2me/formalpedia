-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.sum_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:53.308596+00:00
-- url     : https://prove2.me/submissions/94f83e99-13a4-47ba-883d-8ccd94195065

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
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
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution {I : Type} [Fintype I] {e : I → A.A}
    (he : CompleteOrthogonalIdempotents e) : ∑ i, τ (e i) = 1 := by
  have ho : OrthogonalIdempotents fun i => τ (e i) :=
    ⟨fun i => by
      change τ (e i) * τ (e i) = τ (e i)
      rw [← map_mul, (he.idem i).eq], fun i j hij => by
      change τ (e i) * τ (e j) = 0
      rw [← map_mul, he.ortho hij, WittVector.teichmuller_zero]⟩
  have hu : IsIdempotentElem (1 - ∑ i, τ (e i)) := ho.isIdempotentElem_sum.one_sub
  have h0 : (1 - ∑ i, τ (e i)) ∈ Ideal.span {(l : A.W)} := by
    rw [A.mem_span_l_iff, ← WittVector.constantCoeff_apply, map_sub, map_one, map_sum]
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rw [he.complete, sub_self]
  have hz : (1 - ∑ i, τ (e i)) = 0 :=
    IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {(l : A.W)}) A.W) _ fun k => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      rcases k with _ | k
      · simp
      · rw [← hu.pow_succ_eq k]
        exact Ideal.pow_mem_pow h0 _
  exact (sub_eq_zero.1 hz).symm
end GlobalTheory.CompanionTheory.FixW
