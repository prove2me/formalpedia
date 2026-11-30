-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.frobenius_dividedXi_mem_span_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:00:31.821491+00:00
-- url     : https://prove2.me/submissions/82f360b3-dce7-49b1-b983-133ba6c9fec3

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_TwFil_factorial_mul_divided_power_xi
import Theorems.hex_a9.hex_8e.Thm_GlobalTheory_CompanionTheory_TwFil_natCast_cancel
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_TwFil_exists_phi_xi
import Theorems.hex_11.hex_ac.Thm_GlobalTheory_CompanionTheory_TwFil_exists_factorial_mul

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
theorem _root_.solution (A : PAlg l) (k : ℕ) (hk : 1 ≤ k) :
    A.pdOk_frob.acr0 (A.dxi0 k) ∈ Ideal.span {(l : A.Acr0)} := by
  obtain ⟨v, hv⟩ := exists_phi_xi A
  obtain ⟨w, hw⟩ := exists_factorial_mul A k hk
  refine Ideal.mem_span_singleton'.2 ⟨algebraMap A.W A.Acr0 w * v ^ k, ?_⟩
  apply natCast_cancel A k.factorial_ne_zero
  have h1 : (k.factorial : A.Acr0) * A.pdOk_frob.acr0 (A.dxi0 k) = ((l : A.Acr0) * v) ^ k := by
    rw [← hv, ← map_pow, ← factorial_mul_divided_power_xi, map_mul, map_natCast]
  have h2 : (k.factorial : A.Acr0) * algebraMap A.W A.Acr0 w = (l : A.Acr0) ^ (k - 1) := by
    rw [← map_natCast (algebraMap A.W A.Acr0), ← map_mul, hw, map_pow, map_natCast]
  rw [h1]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  linear_combination (v ^ (m + 1) * (l : A.Acr0)) * h2
end GlobalTheory.CompanionTheory.TwFil
