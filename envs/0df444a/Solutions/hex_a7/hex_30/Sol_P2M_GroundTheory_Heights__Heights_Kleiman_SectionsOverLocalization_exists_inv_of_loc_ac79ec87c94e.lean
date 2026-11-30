-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:04.606927+00:00
-- url     : https://prove2.me/submissions/980dfe43-08bb-466b-a4b7-71af220239e2

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (x : Fin (N + 1) → Ω)
    (h : ∀ P : Ideal A, P.IsPrime → ∃ i, x i ≠ 0 ∧ ∀ a, x a / x i ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A P) :
    ∃ Q' : Submodule A Ω, Submodule.span A (Set.range x) * Q' = 1 := by
  classical
  let Q' : Submodule A Ω :=
    { carrier := {w | ∀ a, x a * w ∈ A}
      add_mem' := fun {u v} hu hv a => by rw [mul_add]; exact A.add_mem (hu a) (hv a)
      zero_mem' := fun a => by rw [mul_zero]; exact A.zero_mem
      smul_mem' := fun c w hw a => by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact A.mul_mem c.2 (hw a) }
  refine ⟨Q', le_antisymm ?_ ?_⟩
  · rw [Submodule.mul_le]
    intro z hz w hw
    rw [Submodule.mem_one]
    have hzw : z * w ∈ A := by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨a, rfl⟩ := hz; exact hw a
      | zero => rw [zero_mul]; exact A.zero_mem
      | add u v _ _ hu hv => rw [add_mul]; exact A.add_mem hu hv
      | smul c u _ hu => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact A.mul_mem c.2 hu
    exact ⟨⟨z * w, hzw⟩, rfl⟩
  · rw [Submodule.one_le]
    by_contra h1
    let J : Ideal A := Submodule.comap (Algebra.linearMap A Ω) (Submodule.span A (Set.range x) * Q')
    have hJ : J ≠ ⊤ := by
      intro hJ
      apply h1
      have : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
      simpa [J] using this
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal J hJ
    have := hP.isPrime
    obtain ⟨i, hi, hdiv⟩ := h P hP.isPrime
    have hfr : ∀ a, ∃ u v : A, v ∉ P ∧ x a / x i = (u : Ω) / v := fun a => mem_locIn.mp (hdiv a)
    choose u v hv huv using hfr
    let V : A := ∏ a, v a
    have hV : V ∉ P := by
      intro hV'
      obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp hV'
      exact hv a ha
    have hw : (V : Ω) / x i ∈ Q' := by
      intro a
      have hva := coe_ne_zero_of_not_mem (hv a)
      have hprod : (V : Ω) = v a * ∏ b ∈ Finset.univ.erase a, (v b : Ω) := by
        simp only [V]
        push_cast
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
      have e : x a * ((V : Ω) / x i) = u a * ∏ b ∈ Finset.univ.erase a, (v b : Ω) := by
        calc x a * ((V : Ω) / x i) = (x a / x i) * V := by ring
          _ = ((u a : Ω) / v a) * (v a * ∏ b ∈ Finset.univ.erase a, (v b : Ω)) := by rw [huv, hprod]
          _ = u a * ∏ b ∈ Finset.univ.erase a, (v b : Ω) := by field_simp
      rw [e]
      exact A.mul_mem (u a).2 (Subalgebra.prod_mem _ fun b _ => (v b).2)
    have hmem : (V : Ω) ∈ Submodule.span A (Set.range x) * Q' := by
      have := Submodule.mul_mem_mul
        (Submodule.subset_span ⟨i, rfl⟩ : x i ∈ Submodule.span A (Set.range x)) hw
      rwa [mul_div_cancel₀ _ hi] at this
    exact hV (hJP hmem)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
