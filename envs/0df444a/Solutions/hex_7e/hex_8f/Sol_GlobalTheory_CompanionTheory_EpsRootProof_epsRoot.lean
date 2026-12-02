-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsRootProof.epsRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:28.719371+00:00
-- url     : https://prove2.me/submissions/f07b0555-e60b-42f5-b259-a8fd83ac1fef

import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltIterateSymmEpsilon
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_CompanionTheory_EpsRootProof_iterate_symm_pow
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_CompanionTheory_EpsRootProof_untilt_iterate_symm_epsilon
import Theorems.hex_cb.hex_d9.Thm_GlobalTheory_CompanionTheory_EpsRootProof_sharp_s_eq_oC_untilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsRootProof
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.CompanionTheory.EpsRootProof
theorem _root_.solution : CrystallineSemistableComparison.E.EpsRoot := by
  intro l _ n
  exact ⟨((_root_.frobeniusEquiv (Ob l) l).symm^[n]) (epsilon l), iterate_symm_pow _ n, fun A => by
    rw [sharp_s_eq_oC_untilt, untilt_iterate_symm_epsilon]⟩
end GlobalTheory.CompanionTheory.EpsRootProof
