-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.exists_phi_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:08.873269+00:00
-- url     : https://prove2.me/submissions/f6b48648-2aa6-4627-b247-ae2566f0b95a

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_8e.hex_9e.Thm_GlobalTheory_CompanionTheory_TwFil_exists_phiW
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_TwFil_factorial_mul_divided_power_xi
import Theorems.hex_de.hex_52.Thm_GlobalTheory_CompanionTheory_TwFil_acrisZero_map_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.TwFil
theorem _root_.solution (A : PAlg l) :
    ∃ v : A.Acr0, A.pdOk_frob.acr0 (algebraMap A.W A.Acr0 A.xi) = (l : A.Acr0) * v := by
  obtain ⟨y, hy⟩ := exists_phiW A A.xi
  refine ⟨((l - 1).factorial : A.Acr0) * A.dxi0 l + algebraMap A.W A.Acr0 y, ?_⟩
  rw [acrisZero_map_algebraMap]
  change algebraMap A.W A.Acr0 (A.phiW A.xi) = _
  rw [hy, map_add, map_pow, ← factorial_mul_divided_power_xi, map_mul, map_natCast, mul_add, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_factorial_pred (Fact.out : l.Prime).ne_zero]
end GlobalTheory.CompanionTheory.TwFil
