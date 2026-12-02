-- Prove2me | solution 1 for GlobalTheory.FibreVol.exists_measurable_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:24:50.684395+00:00
-- url     : https://prove2.me/submissions/be7339a7-b2a3-4a02-bc25-7553910f9f46

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_16.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSpecialUnitaryProductChartFormula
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
open GlobalTheory GlobalTheory.FibreVol
namespace GlobalTheory.FibreVol
theorem _root_.solution {α β : Type} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β] (M : α → β) (s : Set α)
    (hs : MeasurableSet s) (hM : ContinuousOn M s) (hinj : Set.InjOn M s) (ψ : α → ℝ≥0∞) (hψ : Measurable ψ) :
    ∃ φ : β → ℝ≥0∞, Measurable φ ∧ (∀ a ∈ s, φ (M a) = ψ a) ∧ ∀ y, y ∉ M '' s → φ y = 0 := by
  classical
  let φ : β → ℝ≥0∞ := fun y => if h : ∃ a ∈ s, M a = y then ψ h.choose else 0
  have hφs : ∀ a ∈ s, φ (M a) = ψ a := by
    intro a ha
    have h : ∃ a' ∈ s, M a' = M a := ⟨a, ha, rfl⟩
    simp only [φ, dif_pos h]
    rw [hinj h.choose_spec.1 ha h.choose_spec.2]
  have hφ0 : ∀ y, y ∉ M '' s → φ y = 0 := by
    intro y hy
    have h : ¬ ∃ a ∈ s, M a = y := fun ⟨a, ha, e⟩ => hy ⟨a, ha, e⟩
    simp only [φ, dif_neg h]
  refine ⟨φ, fun t ht => ?_, hφs, hφ0⟩
  have e : φ ⁻¹' t = M '' (s ∩ ψ ⁻¹' t) ∪ {y | y ∉ M '' s ∧ (0 : ℝ≥0∞) ∈ t} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
    by_cases hy : y ∈ M '' s
    · obtain ⟨a, ha, rfl⟩ := hy
      rw [hφs a ha]
      constructor
      · intro h; exact Or.inl ⟨a, ⟨ha, h⟩, rfl⟩
      · rintro (⟨a', ⟨ha', h⟩, e⟩ | ⟨h, -⟩)
        · rwa [← hinj ha' ha e]
        · exact absurd ⟨a, ha, rfl⟩ h
    · rw [hφ0 y hy]
      constructor
      · intro h; exact Or.inr ⟨hy, h⟩
      · rintro (⟨a', ⟨ha', -⟩, e⟩ | ⟨-, h⟩)
        · exact absurd ⟨a', ha', e⟩ hy
        · exact h
  rw [e]
  refine MeasurableSet.union ((hs.inter (hψ ht)).image_of_continuousOn_injOn
    (hM.mono Set.inter_subset_left) (hinj.mono Set.inter_subset_left)) ?_
  by_cases h0 : (0 : ℝ≥0∞) ∈ t
  · have : {y | y ∉ M '' s ∧ (0 : ℝ≥0∞) ∈ t} = (M '' s)ᶜ := by ext y; simp [h0]
    rw [this]; exact (hs.image_of_continuousOn_injOn hM hinj).compl
  · have : {y | y ∉ M '' s ∧ (0 : ℝ≥0∞) ∈ t} = ∅ := by ext y; simp [h0]
    rw [this]; exact MeasurableSet.empty
end GlobalTheory.FibreVol
