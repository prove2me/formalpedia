-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.mem_Fix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:09:01.552686+00:00
-- url     : https://prove2.me/submissions/725ce448-e5dd-4406-ab12-62a06eb17478

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_FixW_phiW_teichmuller
import Theorems.hex_9d.hex_07.Thm_GlobalTheory_CompanionTheory_FixW_exists_idemSum
import Theorems.hex_6e.hex_55.Thm_GlobalTheory_CompanionTheory_FixW_exists_rep
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) (x : A.Wn n),
    x ∈ A.Fix n ↔ ∃ e : ZMod (l ^ n) → A.A,
      (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
       CompleteOrthogonalIdempotents e) ∧ x = A.idemSum n e := by
  intro l _ A n x
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : A.phiW y - y ∈ Ideal.span {(l : A.W) ^ n} := Ideal.Quotient.eq.1 hx
    obtain ⟨I, _, v, e, he, hm⟩ := exists_rep A n y h
    obtain ⟨e', he', h'⟩ := exists_idemSum A n v e he
    exact ⟨e', he', (Ideal.Quotient.eq.2 hm).trans h'⟩
  · rintro ⟨e, he, rfl⟩
    change wnMap A.frob n (A.idemSum n e) = A.idemSum n e
    rw [idemSum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_natCast]
    congr 1
    exact congrArg (Ideal.Quotient.mk _) (phiW_teichmuller A (he.idem c))
end GlobalTheory.CompanionTheory.FixW
