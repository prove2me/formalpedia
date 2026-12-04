-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerNI.tw_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:27:58.972491+00:00
-- url     : https://prove2.me/submissions/b6fb5c42-f5dd-4c92-b940-a27c4b97162d

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_68.hex_67.Thm_CrystallineSemistableComparison_PAlg_dpow_mem_fil
import Theorems.hex_e5.hex_76.Thm_GlobalTheory_CompanionTheory_ExpandKer_fil_anti
import Theorems.hex_72.hex_04.Thm_GlobalTheory_CompanionTheory_PDMap_dpow_mem_fil
import Theorems.hex_e1.hex_24.Thm_GlobalTheory_CompanionTheory_PDMap_fil_anti
import Theorems.hex_97.hex_5e.Thm_GlobalTheory_CompanionTheory_PDMap_fil_mul_le
import Theorems.hex_d5.hex_44.Thm_GlobalTheory_CompanionTheory_RootsDivide_sub_one_dvd
import Theorems.hex_67.hex_07.Thm_GlobalTheory_CompanionTheory_ThickHom_isNilpotent_of_mem
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_b7.hex_99.Thm_GlobalTheory_T_epsilon_cyclotomic_element_properties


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerNI
theorem _root_.solution (ε : Eps l) (k : Bool) (n : ℕ) (hn : IsNilpotent (l : (base l).Acr n)) (ρ : ℕ → ℕ) (hρ : Slow ρ)
    (m c : ℕ) (hc : ¬ l ^ m ∣ c) :
    ∃ w ξ : (base l).Acr n, (base l).cris n ε.μ = ((base l).cris n (ε.qk m ^ c) - 1) * w * ξ ∧ IsNilpotent ξ ∧
      ∀ r, Ideal.span {ξ} * fil (DD k (base l) n) (ρ r) ≤ fil (DD k (base l) n) (ρ (r + 1)) := by
  obtain ⟨-, hq, hξ, hμ, -⟩ := GlobalTheory.T.epsilon_cyclotomic_element_properties ε
  have hl : (l : ℕ) ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hI : ∀ x ∈ JJ k (base l) n, IsNilpotent x := fun x hx =>
    GlobalTheory.CompanionTheory.ThickHom.isNilpotent_of_mem (DD k (base l) n) hl hn hx
  have h0 : IsNilpotent ((base l).cris n (ε.qk 0) - 1) := by
    have := hI _ (ε.μ_mem k (base l) n)
    rwa [Eps.μ, map_sub, map_one] at this
  obtain ⟨w, hw⟩ := GlobalTheory.CompanionTheory.RootsDivide.sub_one_dvd l Fact.out (fun j => (base l).cris n (ε.qk j)) hn
    (fun j => by rw [← map_pow, hq]) h0 m c hc
  set ξ := (base l).cris n (∑ i ∈ Finset.range l, ε.qk 1 ^ i) with hξd
  have hξI : ξ ∈ JJ k (base l) n := fil_le k (base l) n (hξ (base l) n)
  refine ⟨w, ξ, ?_, hI _ hξI, fun r => ?_⟩
  · have : (base l).cris n ε.μ = ((base l).cris n (ε.qk 1) - 1) * ξ := by
      rw [hμ, map_mul, map_sub, map_one]
    rw [this, map_pow]
    have hw' : (base l).cris n (ε.qk 1) - 1 = ((base l).cris n (ε.qk m) ^ c - 1) * w := hw
    rw [hw']
  · rw [Ideal.span_singleton_mul_le_iff]
    intro x hx
    have h1 : ξ ∈ fil (DD k (base l) n) 1 := by
      have := GlobalTheory.CompanionTheory.PDMap.dpow_mem_fil (DD k (base l) n) hξI 1
      rwa [(DD k (base l) n).dpow_one hξI] at this
    have h2 := GlobalTheory.CompanionTheory.PDMap.fil_mul_le (DD k (base l) n) 1 (ρ r) (Ideal.mul_mem_mul h1 hx)
    exact GlobalTheory.CompanionTheory.PDMap.fil_anti (DD k (base l) n) (by have := hρ.2 r; omega) h2
end GlobalTheory.CompanionTheory.TowerNI
