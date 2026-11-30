-- Prove2me | solution 1 for CompanionTheory.ThKR.Sieg.char_eq_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:57.574089+00:00
-- url     : https://prove2.me/submissions/d5eccbd1-764d-4dde-82ce-fb661d400760

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {H N : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
namespace CompanionTheory.ThKR.Sieg
theorem _root_.solution (ι : N →* H) (hι : Continuous ι) (π : H → N) (hπ : Continuous π)
    (hmul : ∀ x p, π (ι x * p) = x * π p) (φ : H ≃ₜ* H) (ψ : N ≃ₜ* N) (h1 : ∀ p, π (φ p) = ψ (π p))
    (h2 : ∀ p, (ι (π (φ p)))⁻¹ * φ p = (ι (π p))⁻¹ * p) : mulEquivHaarChar φ = mulEquivHaarChar ψ := by
  let l : H → H := fun p => (ι (π p))⁻¹ * p
  have hl : Continuous l := (hι.comp hπ).inv.mul continuous_id
  obtain ⟨E, hE, hE1⟩ := exists_compact_mem_nhds (l 1)
  let T : Set H := l ⁻¹' E
  let ν : Measure H := haar
  let m : Measure N := (ν.restrict T).map π
  have hm : ∀ A, MeasurableSet A → m A = ν (π ⁻¹' A ∩ T) := fun A hA => by
    rw [Measure.map_apply hπ.measurable hA, Measure.restrict_apply (hπ.measurable hA)]
  have : IsMulLeftInvariant m := (forall_measure_preimage_mul_iff m).1 fun x A hA => by
    rw [hm _ hA, hm _ (measurable_const_mul x hA), ← measure_preimage_mul ν (ι x) (π ⁻¹' A ∩ T)]
    congr 1
    ext p
    simp [T, l, hmul, mul_assoc]
  have : IsFiniteMeasureOnCompacts m := ⟨fun C hC => by
    rw [hm _ hC.measurableSet]
    refine (measure_mono ?_).trans_lt ((hC.image hι).mul hE).measure_lt_top
    rintro p ⟨hp, hp'⟩
    exact ⟨_, ⟨_, hp, rfl⟩, _, hp', by simp [l]⟩⟩
  have hc := isMulLeftInvariant_eq_smul m (haar : Measure N)
  set c := haarScalarFactor m (haar : Measure N)
  have hc0 : c ≠ 0 := fun e => by
    have h0 : m univ = 0 := by rw [hc, e]; simp
    rw [hm _ MeasurableSet.univ, preimage_univ, univ_inter] at h0
    exact (measure_pos_of_mem_nhds ν (hl.continuousAt.preimage_mem_nhds hE1)).ne' h0
  obtain ⟨A, hA, hA1⟩ := exists_compact_mem_nhds (1 : N)
  have hA' : IsCompact (ψ ⁻¹' A) := ψ.toHomeomorph.isCompact_preimage.2 hA
  have e1 := mulEquivHaarChar_smul_preimage ν (X := π ⁻¹' A ∩ T) φ
  have e2 := mulEquivHaarChar_smul_preimage (haar : Measure N) (X := A) ψ
  have e3 : φ ⁻¹' (π ⁻¹' A ∩ T) = π ⁻¹' (ψ ⁻¹' A) ∩ T := by
    ext p
    simp only [mem_preimage, mem_inter_iff, T, l]
    rw [h2 p, h1 p]
  rw [e3, ← hm _ hA'.measurableSet, ← hm _ hA.measurableSet, hc, Measure.smul_apply, Measure.smul_apply, ← e2,
    smul_comm c] at e1
  have h3 : (c • (haar : Measure N) (ψ ⁻¹' A)) ≠ 0 := by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hc0) (measure_pos_of_mem_nhds _
      (ψ.continuous.continuousAt.preimage_mem_nhds (x := 1) (by simpa using hA1))).ne'
  have h4 : (c • (haar : Measure N) (ψ ⁻¹' A)) ≠ ⊤ := by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hA'.measure_lt_top.ne
  rw [ENNReal.smul_def, ENNReal.smul_def (mulEquivHaarChar ψ), smul_eq_mul, smul_eq_mul] at e1
  exact_mod_cast (ENNReal.mul_left_inj h3 h4).1 e1
end CompanionTheory.ThKR.Sieg
