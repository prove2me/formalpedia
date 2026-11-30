-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.prod_dpow_mem_coefFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:05.239131+00:00
-- url     : https://prove2.me/submissions/3a078018-e141-4aba-915c-7106465e06bc

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_15.hex_cc.Thm_GlobalTheory_CompanionTheory_PDFil_dpow_mem_coefFil
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.CompanionTheory.PDFil
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (l : List (ℕ × Q.P)) (hl : ∀ p ∈ l, p.2 ∈ Q.ext J) :
    (l.map fun p ↦ η.dpow p.1 p.2).prod ∈ coefFil δ Q (l.map Prod.fst).sum := by
  induction l with
  | nil => simpa using mem_coefFil_zero δ Q 1
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_coefFil δ Q (dpow_mem_coefFil δ Q η h (hl p (by simp)) p.1)
      (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
end GlobalTheory.CompanionTheory.PDFil
