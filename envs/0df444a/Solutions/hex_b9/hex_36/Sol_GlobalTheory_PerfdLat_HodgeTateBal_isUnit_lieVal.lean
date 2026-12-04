-- Prove2me | solution 1 for GlobalTheory.PerfdLat.HodgeTateBal.isUnit_lieVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:13.21916+00:00
-- url     : https://prove2.me/submissions/8ddb44d9-837d-42cc-bb83-1f264eb73553

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_87.hex_26.Thm_GlobalTheory_PerfdLat_PrismData_toLie_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
namespace GlobalTheory.PerfdLat.HodgeTateBal
theorem _root_.solution (S : CycPerfd p) : IsUnit (lieVal D S) := by
  obtain ⟨m, hm⟩ := D.toLie_surjective (PDivGroup.mu p S.R) (muLieGen p S.R)
  have h1 : D.toLie (PDivGroup.mu p S.R) m = fontaineTheta S.R p (D.eCoord S m) • D.toLie _ (D.e S) := by
    conv_lhs => rw [← D.eCoord_smul m]
    exact map_smulₛₗ _ _ _
  have h2 := LinearMap.congr_fun (hm.symm.trans h1) (dlogT p S.R)
  rw [muLieGen_dlogT, LinearMap.smul_apply, smul_eq_mul] at h2
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h2.symm)
end GlobalTheory.PerfdLat.HodgeTateBal
