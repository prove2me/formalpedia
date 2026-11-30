-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.pdOk_twBack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:00:00.132521+00:00
-- url     : https://prove2.me/submissions/aa57e6a4-3cb1-4610-b07b-394c047c229e

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_27.hex_9d.Thm_GlobalTheory_CompanionTheory_TwFil_dpw_mul
import Theorems.hex_ed.hex_a1.Thm_GlobalTheory_CompanionTheory_TwFil_exists_twBack_xi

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
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) : PdOk (twBack σ A) := fun k => by
  obtain ⟨c, hc⟩ := exists_twBack_xi σ A
  rw [hc, dpw_mul]
  exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ c) k) ((tw σ A).dpw_xi_mem k)
end GlobalTheory.CompanionTheory.TwFil
