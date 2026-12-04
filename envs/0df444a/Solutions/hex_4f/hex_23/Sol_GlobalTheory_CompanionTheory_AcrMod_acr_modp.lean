-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AcrMod.acr_modp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:05:04.411302+00:00
-- url     : https://prove2.me/submissions/b421b6c6-0428-4ee5-8bf9-991add7df8e8

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_CompanionTheory_AcrMod_fil_extend
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_CompanionTheory_AcrMod_exists_pi
import Theorems.hex_c3.hex_51.Thm_GlobalTheory_CompanionTheory_AcrMod_fil_eq_map
import Theorems.hex_66.hex_67.Thm_GlobalTheory_CompanionTheory_AcrMod_jj_eq_map
import Theorems.hex_c5.hex_a5.Thm_GlobalTheory_CompanionTheory_AcrMod_fil_pdFil
import Theorems.hex_6c.hex_42.Thm_GlobalTheory_CompanionTheory_AcrMod_pfil_pow
import Theorems.hex_09.hex_d1.Thm_GlobalTheory_CompanionTheory_AcrMod_uJ_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
namespace GlobalTheory.CompanionTheory.AcrMod
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ), (∃ π : A.A →+* A.Acr n ⧸ A.PFil n, (∀ a, π a = Ideal.Quotient.mk _ (A.toAcr n (WittVector.teichmuller l a))) ∧ Function.Surjective π ∧ π A.pi = 0 ∧ (n ≠ 0 → RingHom.ker π = Ideal.span {A.pi})) ∧ (∀ r, A.Fil n r = ((base l).Fil n r).map (mapAcr A.fromBase n)) ∧ (∀ k, JJ k A n = (JJ k (base l) n).map (mapAcr A.fromBase n)) ∧ (∀ r, fil (A.pdFil n) r = A.Fil n r) ∧ (∀ k r, fil (DD k A n) r = (fil (DD k (base l) n) r).map (mapAcr A.fromBase n)) ∧ (∀ x ∈ A.PFil n, IsNilpotent x ∧ x ^ l ∈ Ideal.span {(l : A.Acr n)}) ∧ ∀ k, n ≠ 0 → Function.Surjective (uJ k A n) ∧ RingHom.ker (uJ k A n) ≤ (⊥ : Ideal A.U).jacobson := by
  intro l _ A n
  exact ⟨exists_pi A n, fil_eq_map A n, jj_eq_map A n, fil_pdFil A n,
    fun k r => fil_extend _ _ _ (jj_eq_map A n k) (dd_map k A.fromBase n) r,
    pfil_pow A n, fun k hn => uJ_facts A n k hn⟩
end GlobalTheory.CompanionTheory.AcrMod
