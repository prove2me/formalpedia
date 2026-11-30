-- Prove2me | solution 1 for GlobalTheory.FibreInvariance.fibre_finite_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:44.800856+00:00
-- url     : https://prove2.me/submissions/472ded62-778b-46bb-8860-497a994b81e1

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_2c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariant
import Theorems.hex_e8.hex_e9.Thm_GlobalTheory_FibreInvariance_qf_continuous
import Theorems.hex_26.hex_af.Thm_GlobalTheory_FibreInvariance_isDxDq_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_80.hex_76.Thm_GlobalTheory_IsFibreFamily_eq_at
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.FibreInvariance
variable {P Q : ℕ}
namespace GlobalTheory.FibreInvariance
theorem _root_.solution : ∀ (P Q : ℕ) (fib : ℝ → Measure (Sp P Q)) (β : ℝ), IsDxDq fib →
    β ≠ 0 → IsFiniteMeasureOnCompacts (fib β) ∧
      ∀ g : UpqT P Q, (fib β).map (act g) = fib β := by
  intro P Q fib β h hβ
  have hq : Continuous (qf : Sp P Q → ℝ) := qf_continuous
  have hO : IsOpen {x : Sp P Q | x ≠ 0} := isOpen_ne
  have hz : qf (0 : Sp P Q) = 0 := by simp [qf]
  have hqO : qf ⁻¹' {β} ⊆ {x : Sp P Q | x ≠ 0} := by
    rintro x hx rfl
    apply hβ
    rw [← (hx : qf (0 : Sp P Q) = β), hz]
  refine ⟨⟨fun K hK => ?_⟩, fun g => ?_⟩
  · have h' : IsFibreFamily (dx P Q) qf id {x | x ≠ 0} volume Set.univ fib := h
    obtain ⟨h1, -, h3⟩ := h'
    have hb : 0 < |β| := abs_pos.mpr hβ
    have hK' : IsCompact (K ∩ qf ⁻¹' {β}) := hK.inter_right (isClosed_singleton.preimage hq)
    have hT : IsClosed {x : Sp P Q | |qf x| ≤ |β| / 2} :=
      isClosed_le (continuous_abs.comp hq) continuous_const
    have hdisj : Disjoint (K ∩ qf ⁻¹' {β}) {x : Sp P Q | |qf x| ≤ |β| / 2} := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hx⟩ hx2
      have hx' : qf x = β := hx
      rw [Set.mem_ofPred_eq, hx'] at hx2
      linarith
    obtain ⟨φ, hφ1, hφ0, hφs, -⟩ := exists_continuous_one_zero_of_isCompact hK' hT hdisj
    have hsupp : tsupport φ ⊆ {x : Sp P Q | x ≠ 0} := by
      have hcl : tsupport φ ⊆ {x : Sp P Q | |β| / 2 ≤ |qf x|} := by
        apply closure_minimal _ (isClosed_le continuous_const (continuous_abs.comp hq))
        intro x hx
        by_contra hc
        have hc' : ¬ (|β| / 2 ≤ |qf x|) := hc
        exact hx (hφ0 (show |qf x| ≤ |β| / 2 from le_of_lt (not_le.mp hc')))
      intro x hx hx0
      have hx2 := hcl hx
      rw [Set.mem_ofPred_eq, hx0, hz, abs_zero] at hx2
      linarith
    obtain ⟨hint, -⟩ := h3 φ φ.continuous hφs hsupp
    have hfin := (hint β (Set.mem_univ β)).lintegral_lt_top
    have hnull : fib β (qf ⁻¹' {β} ∩ {x | x ≠ 0})ᶜ = 0 := h1 β
    have hmeas : Measurable fun x => ENNReal.ofReal (φ x) :=
      ENNReal.measurable_ofReal.comp φ.continuous.measurable
    calc fib β K ≤ fib β ((K ∩ qf ⁻¹' {β}) ∪ (qf ⁻¹' {β} ∩ {x | x ≠ 0})ᶜ) := by
          apply measure_mono
          intro x hx
          by_cases hxS : qf x = β
          · exact Or.inl ⟨hx, hxS⟩
          · exact Or.inr fun hx' => hxS hx'.1
      _ ≤ fib β (K ∩ qf ⁻¹' {β}) + fib β (qf ⁻¹' {β} ∩ {x | x ≠ 0})ᶜ := measure_union_le _ _
      _ = ∫⁻ _ in K ∩ qf ⁻¹' {β}, 1 ∂(fib β) := by rw [hnull, add_zero, setLIntegral_one]
      _ ≤ ∫⁻ x in K ∩ qf ⁻¹' {β}, ENNReal.ofReal (φ x) ∂(fib β) :=
          setLIntegral_mono hmeas fun x hx => by rw [hφ1 hx]; simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂(fib β) := setLIntegral_le_lintegral _ _
      _ < ⊤ := hfin
  · exact GlobalTheory.IsFibreFamily_eq_at (dx P Q) qf {x | x ≠ 0} {x | x ≠ 0} {x | x ≠ 0} Set.univ
      Set.univ _ fib β hq.measurable hO subset_rfl subset_rfl hqO isOpen_univ isOpen_univ
      (Set.mem_univ β) (Set.mem_univ β) (isDxDq_map h g) h
end GlobalTheory.FibreInvariance
