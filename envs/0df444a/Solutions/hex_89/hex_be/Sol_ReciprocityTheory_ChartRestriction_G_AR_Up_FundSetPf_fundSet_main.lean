-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf.fundSet_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:29:52.155955+00:00
-- url     : https://prove2.me/submissions/5bcf5e22-378c-4b0f-9eff-a70e95fbc2c3

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_8e.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfD
import Definitions.hex_cf.hex_11.Def_Lemmata_GeneralBFactTer_Imports
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_85.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_R_refl
import Theorems.hex_80.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_R_symm
import Theorems.hex_26.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_R_trans
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_e2.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_meas_Sat
import Theorems.hex_0f.hex_f7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_ae_OmF__9487f78edd9d
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
theorem _root_.solution : FundSetStatement (E := E) := by
  intro r X x0 ho hP
  classical
  have hO : MeasurableSet (OmF X x0) := (ExF.isOpen_OmF X x0).measurableSet
  have hsm : ∀ z, z ∈ OmF X x0 → ∃ O : Set (V (nd X)), IsOpen O ∧ z ∈ O ∧
      ∀ z ∈ O ∩ OmF X x0, ∀ z' ∈ O ∩ OmF X x0, R X x0 z z' → z = z' := fun z hz => small X x0 ho hP hz
  choose! O hOo hzO hOs using hsm
  obtain ⟨t, htO, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := OmF X x0) (f := O)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hOo z hz).mem_nhds (hzO z hz))
  rcases t.eq_empty_or_nonempty with hte | hne
  · have hE : OmF X x0 = ∅ := by rw [hte] at hcov; simpa using hcov
    refine ⟨∅, MeasurableSet.empty, empty_subset _, fun z hz => absurd hz (notMem_empty z), ?_⟩
    filter_upwards [ae_OmF' X x0] with z hz
    rw [hE] at hz; exact absurd hz (notMem_empty z)
  obtain ⟨e, he⟩ := htc.exists_eq_range hne
  have het : ∀ k, e k ∈ OmF X x0 := fun k => htO (by rw [he]; exact mem_range_self k)
  let W : ℕ → Set (V (nd X)) := fun k => O (e k) ∩ OmF X x0
  have hWm : ∀ k, MeasurableSet (W k) := fun k => (hOo (e k) (het k)).measurableSet.inter hO
  have hWO : ∀ k, W k ⊆ OmF X x0 := fun k => inter_subset_right
  refine ⟨⋃ k, W k \ ⋃ j, ⋃ (_ : j < k), Sat X x0 (W j), ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun k => (hWm k).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => meas_Sat X x0 ho (hWm j) (hWO j))
  · exact iUnion_subset fun k => sdiff_subset.trans (hWO k)
  · intro z hz z' hz' γ hγ b hb h
    obtain ⟨k, hzk, hzk'⟩ := mem_iUnion.mp hz
    obtain ⟨k', hzk2, hzk2'⟩ := mem_iUnion.mp hz'
    have hR : R X x0 z' z := ⟨γ⁻¹, X.Γ.inv_mem hγ, b, hb, by rw [h, lact_inv]⟩
    rcases lt_trichotomy k k' with hkk | rfl | hkk
    · exact (hzk2' (mem_iUnion₂.mpr ⟨k, hkk, hzk2.2, z, hzk, hR⟩)).elim
    · exact hOs (e k) (het k) z hzk z' hzk2 (R_symm X x0 hR)
    · exact (hzk' (mem_iUnion₂.mpr ⟨k', hkk, hzk.2, z', hzk2, R_symm X x0 hR⟩)).elim
  · filter_upwards [ae_OmF' X x0] with z hz
    have hex : ∃ k, ∃ z' ∈ W k, R X x0 z z' := by
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (hcov hz)
      rw [he] at hxt
      obtain ⟨k, rfl⟩ := hxt
      exact ⟨k, z, ⟨hzx, hz⟩, R_refl X x0 z⟩
    obtain ⟨z', hz'W, hR⟩ := Nat.find_spec hex
    obtain ⟨δ, hδ, b, hb, h⟩ := hR
    refine ⟨z', mem_iUnion.mpr ⟨Nat.find hex, hz'W, fun hin => ?_⟩, δ⁻¹, X.Γ.inv_mem hδ, b, hb, by rw [← h, lact_inv]⟩
    obtain ⟨j, hj, hz'S⟩ := mem_iUnion₂.mp hin
    obtain ⟨-, z'', hz'', hR'⟩ := hz'S
    exact Nat.find_min hex hj ⟨z'', hz'', R_trans X x0 ⟨δ, hδ, b, hb, h⟩ hR'⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
