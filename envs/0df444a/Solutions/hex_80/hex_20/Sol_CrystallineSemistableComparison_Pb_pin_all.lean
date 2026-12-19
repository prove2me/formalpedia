-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.pin_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T11:11:30.790382+00:00
-- url     : https://prove2.me/submissions/5f499c55-ef7e-4ffb-bedd-7786bd1de8c1

import Mathlib
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Definitions.hex_c6.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BcTens
import Definitions.hex_05.hex_95.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_SmoothModelFiniteLengthLink
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Definitions.hex_20.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirstStatement
import Definitions.hex_e6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitDivisibleOfVanishingLevelStatement
import Definitions.hex_ae.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleFiniteLimitOfLseqStatement
import Definitions.hex_4a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevelStatement
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
import Theorems.hex_e4.hex_a9.Thm_CrystallineSemistableComparison_Pb_lw_fin
import Theorems.hex_ea.hex_48.Thm_CrystallineSemistableComparison_Pb_Fa_pin_ex
import Theorems.hex_e3.hex_93.Thm_CrystallineSemistableComparison_Pb_LsG_ls_seq
import Theorems.hex_18.hex_b6.Thm_CrystallineSemistableComparison_Pb_adicA
import Theorems.hex_2c.hex_12.Thm_CrystallineSemistableComparison_Pb_bc_tens
import Theorems.hex_fe.hex_40.Thm_CrystallineSemistableComparison_Pb_flatW
import Theorems.hex_85.hex_d6.Thm_CrystallineSemistableComparison_Pb_smooth_model_finite_length_link
import Theorems.hex_44.hex_a8.Thm_GlobalTheory_CompanionTheory_BcAcris_bc_tens
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_CompanionTheory_LsRho_kill
import Theorems.hex_6f.hex_de.Thm_GlobalTheory_T_bounded_cokernel_limit_to_level
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_T_finite_length_of_lseq_first
import Theorems.hex_21.hex_3e.Thm_GlobalTheory_T_limit_divisible_of_vanishing_level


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
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K)
variable {N : ℕ} (hT : Mid.TeichmullerCongruence r N)
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (M : Model l K) (j : ℕ) : ∃ (e : ℕ) (α : (sH r M j).lim →+ AW r ⊗[WittVector l r.k] (HSW r M j).lim),
    M.Sm → Fa.Pin l (gH r M j) (nuH r hT M j) e α := by
  by_cases hM : M.Sm
  swap
  · exact ⟨0, 0, fun h => absurd h hM⟩
  obtain ⟨E⟩ := LsG.ls_seq r M hM j
  have ha : ∀ n, IsArtinian (WittVector l r.k) ((HSW r M j).M n) := fun n =>
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (GlobalTheory.T.finite_length_of_lseq_first _ l _ _ E (smooth_model_finite_length_link r M hM j) n)).2
  obtain ⟨c, hc⟩ := GlobalTheory.T.bounded_cokernel_limit_to_level _ l _ _ E ha (lw_fin r M hM (j + 1))
  have := flatW r
  have : IsAdicComplete (Ideal.span {(l : AW r)}) (AW r) := adicA
  obtain ⟨α, hα⟩ := Fa.pin_ex l (WittVector.irreducible l) c (lw_fin r M hM j) E.kill (GlobalTheory.T.limit_divisible_of_vanishing_level _ l _ _ E ha) hc (gH r M j)
    (bc_tens r M hM j) (nuH r hT M j)
  exact ⟨c, α, fun _ => hα⟩
end CrystallineSemistableComparison.Pb
