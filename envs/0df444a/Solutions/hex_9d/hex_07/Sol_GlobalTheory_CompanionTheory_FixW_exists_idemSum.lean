-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.exists_idemSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:04.111589+00:00
-- url     : https://prove2.me/submissions/850a32f3-8265-4bc4-872b-efc4ac952d67

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_CompanionTheory_FixW_coi_push
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_CompanionTheory_FixW_teichmuller_push
import Theorems.hex_54.hex_fc.Thm_GlobalTheory_CompanionTheory_FixW_natCast_val_eq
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
theorem _root_.solution (n : ℕ) {I : Type} [Fintype I] (v : I → ℕ) (e : I → A.A)
    (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : ZMod (l ^ n) → A.A,
      (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
       CompleteOrthogonalIdempotents e') ∧
      Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n}) (∑ i, (v i : A.W) * τ (e i)) =
        A.idemSum n e' := by
  classical
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine ⟨fun c => ∑ i with ((v i : ℕ) : ZMod (l ^ n)) = c, e i, coi_push he _, ?_⟩
  rw [idemSum]
  simp only [teichmuller_push A he, map_sum, map_mul, map_natCast]
  have key : ∀ c : ZMod (l ^ n), ((c.val : ℕ) : A.Wn n) *
      ∑ i with ((v i : ℕ) : ZMod (l ^ n)) = c, Ideal.Quotient.mk _ (τ (e i)) =
      ∑ i with ((v i : ℕ) : ZMod (l ^ n)) = c, (v i : A.Wn n) * Ideal.Quotient.mk _ (τ (e i)) := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.1 hi).2, natCast_val_eq]
  simp only [key]
  rw [Finset.sum_fiberwise]
end GlobalTheory.CompanionTheory.FixW
