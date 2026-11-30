-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.phiW_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:48.01001+00:00
-- url     : https://prove2.me/submissions/9485c547-f8b7-49c9-8629-52649b43a20b

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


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
theorem _root_.solution {a : A.A} (h : IsIdempotentElem a) : A.phiW (τ a) = τ a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : l.Prime).ne_zero
  have h2 : a ^ (k + 1) = a := h.pow_succ_eq k
  rw [show k + 1 = l from hk.symm] at h2
  have : A.frob a = a := h2
  rw [phiW, WittVector.map_teichmuller, this]
end GlobalTheory.CompanionTheory.FixW
