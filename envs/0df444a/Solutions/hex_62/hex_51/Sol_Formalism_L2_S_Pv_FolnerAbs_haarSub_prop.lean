-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerAbs.haarSub_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:38:46.11078+00:00
-- url     : https://prove2.me/submissions/aab94603-4fa5-477b-9128-38f8a26ee1ab

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.FolnerAbs
theorem _root_.solution {S : Set G} {μ ν : Measure G} (hμ : LeftHaarSub S μ) (hν : LeftHaarSub S ν) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν := by
  obtain ⟨hC, h1, hm, hi, -, -, -, -⟩ := id hμ
  let H : Subgroup G := subOf S h1 hm hi
  have hemb : MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe hC.measurableSet
  have key : ∀ ρ : Measure G, LeftHaarSub S ρ →
      (ρ.comap (Subtype.val : H → G)).map Subtype.val = ρ ∧
      IsMulLeftInvariant (ρ.comap (Subtype.val : H → G)) ∧
      SigmaFinite (ρ.comap (Subtype.val : H → G)) ∧ ρ.comap (Subtype.val : H → G) ≠ 0 := by
    intro ρ hρ
    obtain ⟨-, -, -, -, hσ, h0, hc, hl⟩ := hρ
    have hmap : (ρ.comap (Subtype.val : H → G)).map Subtype.val = ρ := by
      rw [hemb.map_comap, Subtype.range_coe_subtype]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hc)
    refine ⟨hmap, ⟨fun s => ?_⟩, ?_, ?_⟩
    · ext A hA
      rw [Measure.map_apply (measurable_const_mul s) hA, hemb.comap_apply, hemb.comap_apply]
      have e : Subtype.val '' ((fun x : H => s * x) ⁻¹' A) =
          (fun y : G => (s : G) * y) ⁻¹' (Subtype.val '' A) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨s * x, hx, rfl⟩
        · rintro ⟨a, ha, hay⟩
          refine ⟨s⁻¹ * a, ?_, ?_⟩
          · show s * (s⁻¹ * a) ∈ A
            rwa [mul_inv_cancel_left]
          · show (s : G)⁻¹ * a = y
            rw [hay, inv_mul_cancel_left]
      rw [e, ← Measure.map_apply (measurable_const_mul (s : G)) (hemb.measurableSet_image' hA),
        hl _ s.2]
    · exact SigmaFinite.of_map _ hemb.measurable.aemeasurable (by rw [hmap]; exact hσ)
    · intro h
      apply h0
      rw [← hmap, h, Measure.map_zero]
  obtain ⟨hμm, hμi, hμσ, hμ0⟩ := key μ hμ
  obtain ⟨hνm, hνi, hνσ, hν0⟩ := key ν hν
  set μ' := μ.comap (Subtype.val : H → G) with hμ'
  set ν' := ν.comap (Subtype.val : H → G) with hν'
  obtain ⟨n, hn⟩ : ∃ n, ν' (spanningSets (μ' + ν') n) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hν0
    rw [← Measure.measure_univ_eq_zero, ← iUnion_spanningSets (μ' + ν')]
    exact measure_iUnion_null hcon
  set A := spanningSets (μ' + ν') n with hA
  have hAm : MeasurableSet A := measurableSet_spanningSets _ n
  have hAfin : (μ' + ν') A < ⊤ := measure_spanningSets_lt_top _ n
  rw [Measure.add_apply] at hAfin
  have hμA : μ' A ≠ ⊤ := (lt_of_le_of_lt le_self_add hAfin).ne
  have hνA : ν' A ≠ ⊤ := (lt_of_le_of_lt le_add_self hAfin).ne
  haveI : BorelSpace H := Subtype.borelSpace (H : Set G)
  haveI : SecondCountableTopology H := by
    first
      | exact inferInstanceAs (SecondCountableTopology (H : Set G))
      | exact TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  haveI : MeasurableMul₂ H := ContinuousMul.measurableMul₂
  haveI : MeasurableInv H := ContinuousInv.measurableInv
  have heq : μ' = (μ' A / ν' A) • ν' := measure_eq_div_smul μ' ν' hn hνA
  refine ⟨μ' A / ν' A, ?_, ENNReal.div_ne_top hμA hn, ?_⟩
  · intro hc
    apply hμ0
    rw [heq, hc, zero_smul]
  · calc μ = μ'.map Subtype.val := hμm.symm
      _ = ((μ' A / ν' A) • ν').map Subtype.val := by rw [← heq]
      _ = (μ' A / ν' A) • ν'.map Subtype.val := Measure.map_smul _ _ _
      _ = (μ' A / ν' A) • ν := by rw [hνm]
end Formalism.L2.S.Pv.FolnerAbs
