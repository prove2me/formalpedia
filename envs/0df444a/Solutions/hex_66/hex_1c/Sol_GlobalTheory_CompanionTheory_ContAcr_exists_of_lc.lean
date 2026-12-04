-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.exists_of_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:17.160774+00:00
-- url     : https://prove2.me/submissions/da67c7ae-373f-4db1-956d-547aa579e619

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution [CompactSpace X] (hcompl : ∀ V, E V + E Vᶜ = 1) (hj : ∀ z b, ev z (j b) = b)
    (h1 : ∀ z (V : Clopens X), z ∈ V → ev z (E V) = 1) (I : Ideal R) (f : X → B) (hf : IsLocallyConstant f)
    (hI : ∀ z, j (f z) ∈ I) : ∃ x ∈ I, ∀ z, ev z x = f z := by
  classical
  have h0 : ∀ z (V : Clopens X), z ∉ V → ev z (E V) = 0 := fun z V hz => by
    have h := congrArg (ev z) (hcompl V)
    rw [map_add, h1 z Vᶜ (by rw [← SetLike.mem_coe, Clopens.coe_compl]; exact hz), map_one] at h
    simpa using h
  let F : B → Clopens X := fun b => ⟨f ⁻¹' {b}, hf.isClopen_fiber b⟩
  have hF : ∀ z b, z ∈ F b ↔ f z = b := fun z b => Iff.rfl
  refine ⟨∑ b ∈ hf.range_finite.toFinset, E (F b) * j b, ?_, fun z => ?_⟩
  · refine Ideal.sum_mem _ fun b hb => ?_
    obtain ⟨z, rfl⟩ := hf.range_finite.mem_toFinset.1 hb
    exact Ideal.mul_mem_left _ _ (hI z)
  · rw [map_sum, Finset.sum_eq_single (f z)]
    · rw [map_mul, h1 z _ ((hF z _).2 rfl), hj, one_mul]
    · intro b _ hb
      rw [map_mul, h0 z _ (fun h => hb ((hF z b).1 h).symm), zero_mul]
    · intro h
      exact absurd (hf.range_finite.mem_toFinset.2 ⟨z, rfl⟩) h
end GlobalTheory.CompanionTheory.ContAcr
