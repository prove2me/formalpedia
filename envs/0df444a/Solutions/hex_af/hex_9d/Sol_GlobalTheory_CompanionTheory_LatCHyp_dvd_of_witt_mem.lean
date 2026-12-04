-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.dvd_of_witt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:08.844136+00:00
-- url     : https://prove2.me/submissions/d2b4ff98-ab2b-4bdf-a642-7033a466dec0

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_56.hex_44.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_22.hex_41.Thm_GroundTheory_PAdicHodge_maximalIdeal_bDeRhamPlus_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution {a : Ainf l} (h : xiB l ∣ wittToBDeRhamPlus (normInteger ℂ_[l]) l a) : xi0 l ∣ a := by
  have h1 : wittToBDeRhamPlus (normInteger ℂ_[l]) l a ∈
      IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[l]) l) := by
    rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus_eq_span (K := ℂ_[l]) (p := l) (ker_theta0 (l := l))]
    exact Ideal.mem_span_singleton.2 h
  rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus (K := ℂ_[l]) (p := l), RingHom.mem_ker,
    IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus] at h1
  have h2 : a ∈ RingHom.ker (theta0 l) := Subtype.ext h1
  rw [ker_theta0] at h2
  exact Ideal.mem_span_singleton.1 h2
end GlobalTheory.CompanionTheory.LatCHyp
