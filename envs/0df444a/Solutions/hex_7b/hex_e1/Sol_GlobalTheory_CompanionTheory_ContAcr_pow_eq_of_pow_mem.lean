-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.pow_eq_of_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:50.161582+00:00
-- url     : https://prove2.me/submissions/f2deb383-5e56-4f09-a536-1a9ba16c92a6

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution {R : Type} [CommRing R] {l n : ℕ} (hl : l.Prime) (hn : (l : R) ^ n = 0) {a b : R}
    (h : (a - b) ^ l ∈ Ideal.span {(l : R)}) : a ^ l ^ n = b ^ l ^ n := by
  cases n with
  | zero =>
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hn.symm)
    exact Subsingleton.elim _ _
  | succ m =>
    have h1 : (l : R) ∣ a ^ l - b ^ l := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (a - b) b
      rw [sub_add_cancel] at hr
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h
      exact ⟨c + (a - b) * b * r, by rw [hr, hc]; ring⟩
    have h2 := dvd_sub_pow_of_dvd_sub h1 m
    rw [hn, zero_dvd_iff, ← pow_mul, ← pow_mul, ← pow_succ'] at h2
    exact sub_eq_zero.1 h2
end GlobalTheory.CompanionTheory.ContAcr
