-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCBase.latBase_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:37.896438+00:00
-- url     : https://prove2.me/submissions/13470f28-544c-4e9c-809f-a8fb46fca36d

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Definitions.hex_da.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationTopEqBot
import Definitions.hex_e2.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFree
import Definitions.hex_51.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeNatDividesLPow
import Definitions.hex_49.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationFg
import Definitions.hex_76.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealIsPrime
import Definitions.hex_31.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealQuotientChain
import Definitions.hex_ea.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeLPowMemSpanOfNotMem
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Definitions.hex_dd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLAdicClosed
import Definitions.hex_89.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBase
import Theorems.hex_55.hex_4b.Thm_GlobalTheory_CompanionTheory_LatCBase_dividedPowerFiltration_anti
import Theorems.hex_44.hex_07.Thm_GlobalTheory_CompanionTheory_LatCHyp_hyp_k
import Theorems.hex_3f.hex_c8.Thm_GlobalTheory_CompanionTheory_LatClosed_closed
import Theorems.hex_ae.hex_7e.Thm_GlobalTheory_CompanionTheory_LatCpl_isAdicComplete_A
import Theorems.hex_3e.hex_cf.Thm_GlobalTheory_CompanionTheory_LatFG_dividedPowerFiltration_fg
import Theorems.hex_f8.hex_e3.Thm_GlobalTheory_CompanionTheory_LatNil_dividedPowerFiltration_eq_bot
import Theorems.hex_1e.hex_84.Thm_GlobalTheory_CompanionTheory_LatPrime_I_isPrime
import Theorems.hex_6a.hex_e1.Thm_GlobalTheory_CompanionTheory_LatVal_val
import Theorems.hex_56.hex_aa.Thm_GlobalTheory_CompanionTheory_Lat_pow_mem_span_sup_I
import Theorems.hex_06.hex_b6.Thm_GlobalTheory_CompanionTheory_Lat_quot_pdP_no_torsion
import Theorems.hex_e8.hex_69.Thm_GlobalTheory_CompanionTheory_LatticeUnit_natCast_dvd_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCBase
namespace GlobalTheory.CompanionTheory.LatCBase
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
    (h : LevHyp l K M) (k : ℕ), 1 ≤ k → ∀ s, k ≤ s → LatBase (lev h k).γ l s := by
  intro l hl K M h k hk s hks
  have H := GlobalTheory.CompanionTheory.LatCHyp.hyp_k l k hk
  show CrystallineSemistableComparison.Pb.LatBase (CrystallineSemistableComparison.Pb.Lat.γ (CrystallineSemistableComparison.Pb.Lat.fk l k) (CrystallineSemistableComparison.xi0 l) l M (h.hc k)) l s
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_bot_iff.mp ((dividedPowerFiltration_anti _ hks).trans
      (GlobalTheory.CompanionTheory.LatNil.dividedPowerFiltration_eq_bot _ _ l M k H (h.hc k)).le)
  · exact GlobalTheory.CompanionTheory.Lat.quot_pdP_no_torsion _ _ l M k H (h.hc k)
  · exact GlobalTheory.CompanionTheory.LatticeUnit.natCast_dvd_pow _ _ l M k H
  · exact GlobalTheory.CompanionTheory.LatFG.dividedPowerFiltration_fg _ _ l M k H (h.hc k)
  · exact GlobalTheory.CompanionTheory.LatPrime.I_isPrime _ _ l M k H
  · exact GlobalTheory.CompanionTheory.LatVal.val _ _ l M k H
  · exact GlobalTheory.CompanionTheory.Lat.pow_mem_span_sup_I _ _ l M k H
  · exact GlobalTheory.CompanionTheory.LatCpl.isAdicComplete_A M H
  · exact GlobalTheory.CompanionTheory.LatClosed.closed _ _ l M k H (h.hc k)
end GlobalTheory.CompanionTheory.LatCBase
