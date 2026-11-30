-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.fou_sb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:14:07.6868+00:00
-- url     : https://prove2.me/submissions/7d8d2fe0-a5a3-4a40-bcd3-3205f77a8e1d

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_ThetaDilations_IsOpenCoset
import Theorems.hex_b1.hex_7e.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_ind_of_mem
import Theorems.hex_65.hex_9e.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_ind_of_not
import Theorems.hex_2e.hex_88.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_ind
import Theorems.hex_4c.hex_53.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_smul
import Theorems.hex_67.hex_62.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_sum
import Theorems.hex_6c.hex_09.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_span
import Theorems.hex_c6.hex_1d.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_level
import Theorems.hex_a1.hex_3f.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_co_perp
import Theorems.hex_aa.hex_4d.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_perp_perp
import Theorems.hex_2a.hex_da.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_meas_perp
import Theorems.hex_e7.hex_b0.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_chi
import Theorems.hex_57.hex_97.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_fou_add
import Theorems.hex_ae.hex_3c.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_fou_smul
import Theorems.hex_bd.hex_ff.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_map_sum_sb
import Theorems.hex_2b.hex_24.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_fou_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {V : Type} [AddCommGroup V] [TopologicalSpace V]
variable [MeasurableSpace V] {χ : V → V → ℂ} {μ : Measure V}
variable (h : NADual V χ μ)
include h
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution {φ : V → ℂ} (hφ : SB φ) : SB (fou χ μ φ) ∧ ∀ x, fou χ μ (fou χ μ φ) x = φ (-x) := by
  have hh := h
  obtain ⟨_, _, -⟩ := hh
  obtain ⟨-, L, -, hL, -, -, hinv⟩ := sb_level h hφ
  obtain ⟨s, hs⟩ := sb_span hφ hL.2 hinv
  have hP := co_perp h hL
  have e1 : ∀ a, fou χ μ (ind a L) = ((μ L).toReal : ℂ) • fun y => ind 0 (perpG h L) y * χ y a := fun a => by
    funext y
    rw [fou_ind h hL, Pi.smul_apply, smul_eq_mul, chi_sym h y]; ring
  have e2 : ∀ a, SB (fou χ μ (ind a L)) := fun a => e1 a ▸ sb_smul _ (sb_chi h (sb_ind 0 hP) a)
  have e3 : fou χ μ φ = ∑ a ∈ s, φ a • fou χ μ (ind a L) := by
    conv_lhs => rw [hs]
    exact map_sum_sb (fun _ _ => fou_add h) (fun c f _ => fou_smul c f) s φ fun a => sb_ind a hL
  refine ⟨e3 ▸ sb_sum _ fun a _ => sb_smul _ (e2 a), fun x => ?_⟩
  rw [e3, map_sum_sb (fun _ _ => fou_add h) (fun c f _ => fou_smul c f) s φ e2]
  conv_rhs => rw [hs]
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  have e4 : fou χ μ (fun y => ind 0 (perpG h L) y * χ y a) x = fou χ μ (ind 0 (perpG h L)) (a + x) := by
    simp only [fou, chi_add' h, mul_assoc]
  rw [e1, fou_smul, Pi.smul_apply, e4, fou_ind h hP, chi_zero h, mul_one, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    meas_perp h hL, Complex.ofReal_one, one_mul]
  have e5 : a + x - 0 ∈ perpG h (perpG h L) ↔ -x - a ∈ L := by
    rw [perp_perp h hL, ← L.neg_mem_iff, sub_zero, neg_add_rev, sub_eq_add_neg]
  by_cases hx : -x - a ∈ L
  · rw [ind_of_mem hx, ind_of_mem (e5.2 hx)]
  · rw [ind_of_not hx, ind_of_not (mt e5.1 hx)]
end PositivityTheory.PlacePermOperatorBicommutantSpan
