-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.coefFil_le_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:46.166914+00:00
-- url     : https://prove2.me/submissions/e4efa958-7050-4cc7-aac4-fcc7f8e50b6d

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_83.hex_33.Thm_GlobalTheory_CompanionTheory_PDFil_dpow_mem_fil
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_CompanionTheory_PDFil_e_mem_ext
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_CompanionTheory_PDFil_algebraMap_mem_fil
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.CompanionTheory.PDFil
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (r : ℕ) {z : Q.P} (hz : z ∈ coefFil δ Q r) : z ∈ GlobalTheory.PDA.fil η r := by
  rw [eq_sum_repr Q z]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  have h1 : Q.e 1 ∈ Q.ext J := e_mem_ext Q J 0
  have hk : Q.e k ∈ GlobalTheory.PDA.fil η k := by
    rw [← h.var k]
    exact dpow_mem_fil η k h1
  rw [Algebra.smul_def]
  exact fil_anti η (by omega)
    (fil_mul_le η _ _ (Ideal.mul_mem_mul (algebraMap_mem_fil δ Q η h _ (hz k)) hk))
end GlobalTheory.CompanionTheory.PDFil
