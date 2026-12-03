-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_exists_flagCoord_eq_3a3fa063721b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:28:03.008866+00:00
-- url     : https://prove2.me/submissions/492a2ab7-fa1a-42d5-8f35-d829687c5c49

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
theorem _root_.solution (w e : Module.Basis (Fin N) Ω E) (k : ℕ) (c : Fin N → Φ)
    (hc : ∀ i : Fin N, k ≤ (i : ℕ) → c i = 0) : ∃ t' : Fin N → Φ, flagCoord w e t' k = c := by
  classical
  refine ⟨fun m => ∑ i, c i * algebraMap Ω Φ (e.repr (w i) m), ?_⟩
  funext i
  have hid : ∀ i' : Fin N, ∑ m, e.repr (w i') m * w.repr (e m) i = w.repr (w i') i := by
    intro i'
    conv_rhs => rw [← e.sum_repr (w i')]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp [smul_eq_mul]
  unfold flagCoord
  split_ifs with h
  · calc ∑ m, (∑ i', c i' * algebraMap Ω Φ (e.repr (w i') m)) * algebraMap Ω Φ (w.repr (e m) i)
        = ∑ i', c i' * algebraMap Ω Φ (∑ m, e.repr (w i') m * w.repr (e m) i) := by
          simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = c i := by
          simp only [hid, Module.Basis.repr_self, Finsupp.single_apply]
          simp
  · exact (hc i (by omega)).symm
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
